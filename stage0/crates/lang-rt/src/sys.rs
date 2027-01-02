//! Minimal host OS primitives for `std/io`, `std/env`, `std/fs`, `std/time`, and `std/process`.

use std::{
    cell::RefCell,
    collections::BTreeMap,
    fs,
    io::{Read as _, Seek as _, SeekFrom, Write as _},
    net::{IpAddr, Shutdown, SocketAddr, TcpListener, TcpStream, ToSocketAddrs as _, UdpSocket},
    path::Path,
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
    thread::{self, JoinHandle},
    time::{Duration, Instant, UNIX_EPOCH},
};

use num_traits::ToPrimitive as _;

use crate::{ObjRef, Object, RtMap, RtStr, Runtime, Value, gc::ObjMut, text};

static TEMP_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

#[derive(Default)]
pub(crate) struct ProcTable {
    next_id: u64,
    children: BTreeMap<u64, ManagedChild>,
}

pub(crate) struct ManagedFile {
    file: fs::File,
}

#[derive(Default)]
pub(crate) struct FileTable {
    next_id: u64,
    files: BTreeMap<u64, Arc<Mutex<ManagedFile>>>,
}

impl FileTable {
    fn insert(&mut self, file: fs::File) -> u64 {
        self.next_id = self.next_id.wrapping_add(1).max(1);
        if self.next_id == 0 {
            self.next_id = 1;
        }
        let id = self.next_id;
        self.files
            .insert(id, Arc::new(Mutex::new(ManagedFile { file })));
        id
    }

    fn get(&self, id: u64) -> Option<Arc<Mutex<ManagedFile>>> {
        self.files.get(&id).cloned()
    }

    fn remove(&mut self, id: u64) -> Option<Arc<Mutex<ManagedFile>>> {
        self.files.remove(&id)
    }
}

const HOST_NET_ID_BIT: u64 = 1u64 << 60;
const NET_READ_CHUNK_CAP: usize = 64 * 1024;

thread_local! {
    static NET_READ_SCRATCH: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TcpSplitState {
    Whole,
    Split {
        reader_open: bool,
        writer_open: bool,
    },
}

struct TcpEntry {
    stream: Arc<TcpStream>,
    state: TcpSplitState,
}

#[derive(Default)]
pub(crate) struct NetTable {
    next_id: u64,
    tcp_streams: BTreeMap<u64, TcpEntry>,
    tcp_listeners: BTreeMap<u64, Arc<TcpListener>>,
    udp_sockets: BTreeMap<u64, Arc<UdpSocket>>,
    #[cfg(unix)]
    unix_streams: BTreeMap<u64, Arc<std::os::unix::net::UnixStream>>,
    #[cfg(unix)]
    unix_listeners: BTreeMap<u64, Arc<std::os::unix::net::UnixListener>>,
}

impl NetTable {
    fn alloc_id(&mut self) -> u64 {
        self.next_id = self.next_id.wrapping_add(1).max(1) & (HOST_NET_ID_BIT - 1);
        if self.next_id == 0 {
            self.next_id = 1;
        }
        self.next_id | HOST_NET_ID_BIT
    }

    fn insert_tcp_stream(&mut self, stream: TcpStream) -> u64 {
        let id = self.alloc_id();
        self.tcp_streams.insert(
            id,
            TcpEntry {
                stream: Arc::new(stream),
                state: TcpSplitState::Whole,
            },
        );
        id
    }

    fn get_tcp_stream(&self, id: u64) -> Option<Arc<TcpStream>> {
        self.tcp_streams.get(&id).map(|e| Arc::clone(&e.stream))
    }

    fn get_tcp_reader(&self, id: u64) -> Option<Arc<TcpStream>> {
        let entry = self.tcp_streams.get(&id)?;
        match entry.state {
            TcpSplitState::Whole
            | TcpSplitState::Split {
                reader_open: true, ..
            } => Some(Arc::clone(&entry.stream)),
            TcpSplitState::Split {
                reader_open: false, ..
            } => None,
        }
    }

    fn get_tcp_writer(&self, id: u64) -> Option<Arc<TcpStream>> {
        let entry = self.tcp_streams.get(&id)?;
        match entry.state {
            TcpSplitState::Whole
            | TcpSplitState::Split {
                writer_open: true, ..
            } => Some(Arc::clone(&entry.stream)),
            TcpSplitState::Split {
                writer_open: false, ..
            } => None,
        }
    }
}

struct ManagedChild {
    child: Child,
    stdout_thread: Option<JoinHandle<Vec<u8>>>,
    stderr_thread: Option<JoinHandle<Vec<u8>>>,
}

impl Drop for ManagedChild {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn some(rt: &mut Runtime, payload: Value) -> Value {
    rt.gc.pin(payload);
    let out = rt.gc.alloc(Object::Tag1 {
        tag: crate::gc::TAG_SOME,
        payload,
    });
    rt.gc.unpin(payload);
    out
}

fn ok(rt: &mut Runtime, payload: Value) -> Value {
    rt.gc.pin(payload);
    let out = rt.gc.alloc(Object::Tag1 {
        tag: crate::gc::TAG_OK,
        payload,
    });
    rt.gc.unpin(payload);
    out
}

fn err_code_str(rt: &mut Runtime, code: i64, message: String) -> Value {
    let code_v = rt.gc.int_i64(code);
    rt.gc.pin(code_v);
    let msg_v = rt.gc.alloc(Object::Str(RtStr::new(message)));
    rt.gc.pin(msg_v);
    let tup = rt.gc.alloc(Object::Tuple(vec![code_v, msg_v]));
    rt.gc.unpin(msg_v);
    rt.gc.unpin(code_v);
    rt.gc.pin(tup);
    let out = rt.gc.alloc(Object::Tag1 {
        tag: crate::gc::TAG_ERR,
        payload: tup,
    });
    rt.gc.unpin(tup);
    out
}

fn io_err_code(err: &std::io::Error) -> i64 {
    use std::io::ErrorKind;
    match err.kind() {
        ErrorKind::UnexpectedEof => 0,
        ErrorKind::BrokenPipe => 1,
        ErrorKind::Interrupted => 2,
        ErrorKind::InvalidInput => 3,
        ErrorKind::PermissionDenied => 4,
        ErrorKind::Unsupported => 5,
        _ => 99,
    }
}

fn env_err_code(err: &std::io::Error) -> i64 {
    use std::io::ErrorKind;
    match err.kind() {
        ErrorKind::NotFound => 0,
        ErrorKind::PermissionDenied => 1,
        ErrorKind::Unsupported => 2,
        _ => 99,
    }
}

fn fs_err_code(err: &std::io::Error) -> i64 {
    use std::io::ErrorKind;
    if let Some(raw) = err.raw_os_error() {
        #[cfg(target_os = "macos")]
        if raw == 62 {
            return 7; // ELOOP
        }
        #[cfg(all(unix, not(target_os = "macos")))]
        if raw == 40 {
            return 7; // ELOOP
        }
    }
    match err.kind() {
        ErrorKind::NotFound => 0,
        ErrorKind::PermissionDenied => 1,
        ErrorKind::AlreadyExists => 2,
        ErrorKind::NotADirectory => 3,
        ErrorKind::IsADirectory => 4,
        ErrorKind::DirectoryNotEmpty => 5,
        ErrorKind::InvalidInput | ErrorKind::InvalidFilename => 6,
        ErrorKind::Unsupported => 8,
        _ => 99,
    }
}

fn proc_err_code(err: &std::io::Error) -> i64 {
    use std::io::ErrorKind;
    match err.kind() {
        ErrorKind::NotFound => 0,
        ErrorKind::PermissionDenied => 1,
        ErrorKind::InvalidInput => 2,
        ErrorKind::TimedOut => 4,
        ErrorKind::Unsupported => 5,
        _ => 99,
    }
}

fn read_str(rt: &Runtime, value: Value) -> Result<String, &'static str> {
    match rt.gc.object(value) {
        Some(ObjRef::Str(s)) => Ok(s.as_str().to_owned()),
        _ => Err("expected str"),
    }
}

fn read_bytes(rt: &Runtime, value: Value) -> Result<Vec<u8>, &'static str> {
    match rt.gc.object(value) {
        Some(ObjRef::Bytes(b)) => Ok(b.to_vec()),
        _ => Err("expected bytes"),
    }
}

fn read_str_array(rt: &Runtime, value: Value) -> Result<Vec<String>, &'static str> {
    let Some(ObjRef::Array(items)) = rt.gc.object(value) else {
        return Err("expected []str");
    };
    let mut out = Vec::with_capacity(items.len());
    for &item in items {
        out.push(read_str(rt, item)?);
    }
    Ok(out)
}

fn read_opt_str(rt: &Runtime, value: Value) -> Result<Option<String>, &'static str> {
    if value == Value::NONE {
        return Ok(None);
    }
    match rt.gc.object(value) {
        Some(ObjRef::Tag1 {
            tag: crate::gc::TAG_SOME,
            payload,
        }) => Ok(Some(read_str(rt, payload)?)),
        _ => Err("expected ?str"),
    }
}

fn read_opt_u64(rt: &Runtime, value: Value) -> Result<Option<u64>, &'static str> {
    if value == Value::NONE {
        return Ok(None);
    }
    match rt.gc.object(value) {
        Some(ObjRef::Tag1 {
            tag: crate::gc::TAG_SOME,
            payload,
        }) => {
            let n = rt
                .gc
                .integer(payload)
                .and_then(|v| v.to_u64())
                .ok_or("expected non-negative int")?;
            Ok(Some(n))
        }
        _ => Err("expected ?int"),
    }
}

fn read_str_map(rt: &Runtime, value: Value) -> Result<Vec<(String, String)>, &'static str> {
    let Some(ObjRef::Map(map)) = rt.gc.object(value) else {
        return Err("expected [str: str]");
    };
    let mut out = Vec::with_capacity(map.len());
    for &(_, k, v) in map.entries() {
        out.push((read_str(rt, k)?, read_str(rt, v)?));
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Io
// ---------------------------------------------------------------------------

pub(crate) fn eprint(rt: &mut Runtime, value: Value) -> Value {
    match read_str(rt, value) {
        Ok(text) => {
            if let Some(buf) = &mut rt.stderr_capture {
                buf.extend_from_slice(text.as_bytes());
            } else {
                let mut stderr = std::io::stderr().lock();
                let _ = stderr.write_all(text.as_bytes());
                let _ = stderr.flush();
            }
            Value::UNIT
        }
        Err(msg) => {
            rt.raise(msg);
            Value::UNIT
        }
    }
}

pub(crate) fn read_stdin_bytes(rt: &mut Runtime) -> Value {
    let mut buf = Vec::new();
    match std::io::stdin().lock().read_to_end(&mut buf) {
        Ok(_) => {
            let payload = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(buf)));
            ok(rt, payload)
        }
        Err(e) => err_code_str(rt, io_err_code(&e), e.to_string()),
    }
}

pub(crate) fn read_stdin_line(rt: &mut Runtime) -> Value {
    use std::io::BufRead as _;

    let mut line = String::new();
    match std::io::stdin().lock().read_line(&mut line) {
        Ok(0) => ok(rt, Value::NONE),
        Ok(_) => {
            let payload = rt.gc.alloc(Object::Str(RtStr::new(line)));
            let opt = some(rt, payload);
            ok(rt, opt)
        }
        Err(e) => err_code_str(rt, io_err_code(&e), e.to_string()),
    }
}

pub(crate) fn read_stdin_exact(rt: &mut Runtime, count: Value) -> Value {
    let Some(n) = rt.gc.integer(count).and_then(|v| v.to_usize()) else {
        return err_code_str(rt, 3, "invalid byte count".to_owned());
    };
    let mut buf = vec![0u8; n];
    match std::io::stdin().lock().read_exact(&mut buf) {
        Ok(()) => {
            let payload = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(buf)));
            ok(rt, payload)
        }
        Err(e) => err_code_str(rt, io_err_code(&e), e.to_string()),
    }
}

// ---------------------------------------------------------------------------
// Env
// ---------------------------------------------------------------------------

pub(crate) fn env_args(rt: &mut Runtime) -> Value {
    let args: Vec<String> = match &rt.argv_override {
        Some(list) => list.clone(),
        None => std::env::args().collect(),
    };
    let arr = rt.gc.alloc(Object::Array(Vec::new()));
    rt.gc.pin(arr);
    for arg in args {
        let s = rt.gc.alloc(Object::Str(RtStr::new(arg)));
        if let Some(ObjMut::Array(items)) = rt.gc.object_mut(arr) {
            items.push(s);
        }
    }
    rt.gc.unpin(arr);
    arr
}

pub(crate) fn env_var(rt: &mut Runtime, name: Value) -> Value {
    let Ok(key) = read_str(rt, name) else {
        return rt.checked(Err("Env::var requires str"));
    };
    let found = std::env::var(key)
        .ok()
        .map(|v| rt.gc.alloc(Object::Str(RtStr::new(v))));
    if let Some(v) = found {
        rt.gc.pin(v);
    }
    let out = text::option(&mut rt.gc, found);
    if let Some(v) = found {
        rt.gc.unpin(v);
    }
    out
}

pub(crate) fn env_vars(rt: &mut Runtime) -> Value {
    let map_val = rt.gc.alloc(Object::Map(RtMap::default()));
    rt.gc.pin(map_val);
    for (k, v) in std::env::vars() {
        let kv = rt.gc.alloc(Object::Str(RtStr::new(k)));
        rt.gc.pin(kv);
        let vv = rt.gc.alloc(Object::Str(RtStr::new(v)));
        let hash = rt.gc.bisim_hash(kv);
        if let Some(ObjMut::Map(map)) = rt.gc.object_mut(map_val) {
            map.push_new(hash, kv, vv);
        }
        rt.gc.unpin(kv);
    }
    rt.gc.unpin(map_val);
    map_val
}

pub(crate) fn env_current_dir(rt: &mut Runtime) -> Value {
    match std::env::current_dir() {
        Ok(path) => {
            let payload = rt
                .gc
                .alloc(Object::Str(RtStr::new(path.to_string_lossy().into_owned())));
            ok(rt, payload)
        }
        Err(e) => err_code_str(rt, env_err_code(&e), e.to_string()),
    }
}

pub(crate) fn env_temp_dir(rt: &mut Runtime) -> Value {
    let path = std::env::temp_dir().to_string_lossy().into_owned();
    rt.gc.alloc(Object::Str(RtStr::new(path)))
}

pub(crate) fn env_home_dir(rt: &mut Runtime) -> Value {
    let home = std::env::var("HOME")
        .ok()
        .filter(|s| !s.is_empty())
        .or_else(|| std::env::var("USERPROFILE").ok().filter(|s| !s.is_empty()));
    let found = home.map(|v| rt.gc.alloc(Object::Str(RtStr::new(v))));
    if let Some(v) = found {
        rt.gc.pin(v);
    }
    let out = text::option(&mut rt.gc, found);
    if let Some(v) = found {
        rt.gc.unpin(v);
    }
    out
}

pub(crate) fn env_executable_path(rt: &mut Runtime) -> Value {
    match std::env::current_exe() {
        Ok(path) => {
            let payload = rt
                .gc
                .alloc(Object::Str(RtStr::new(path.to_string_lossy().into_owned())));
            ok(rt, payload)
        }
        Err(e) => err_code_str(rt, env_err_code(&e), e.to_string()),
    }
}

// ---------------------------------------------------------------------------
// Time
// ---------------------------------------------------------------------------

pub(crate) fn time_now_ns(rt: &mut Runtime) -> Value {
    let ns = rt.now_ns();
    rt.gc.int_i64(ns)
}

pub(crate) fn time_unix_ms(rt: &mut Runtime) -> Value {
    let ms: i64 = match std::time::SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(d) => i64::try_from(d.as_millis()).unwrap_or(i64::MAX),
        Err(e) => {
            let neg = i128::try_from(e.duration().as_millis()).unwrap_or(i128::MAX);
            (-neg).clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
        }
    };
    rt.gc.int_i64(ms)
}

pub(crate) fn time_unix_ns(rt: &mut Runtime) -> Value {
    let ns: i64 = match std::time::SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(d) => i64::try_from(d.as_nanos()).unwrap_or(i64::MAX),
        Err(e) => {
            let neg = i128::try_from(e.duration().as_nanos()).unwrap_or(i128::MAX);
            (-neg).clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
        }
    };
    rt.gc.int_i64(ns)
}

pub(crate) fn time_local_offset_sec(rt: &mut Runtime, unix_seconds: i64) -> Value {
    let val =
        lang_rt_core::local_offset_seconds(unix_seconds).map_or(i64::from(i32::MIN), i64::from);
    rt.gc.int_i64(val)
}

// ---------------------------------------------------------------------------
// Fs
// ---------------------------------------------------------------------------

fn file_kind_tag(ft: &fs::FileType) -> i64 {
    if ft.is_file() {
        0
    } else if ft.is_dir() {
        1
    } else if ft.is_symlink() {
        2
    } else {
        3
    }
}

pub(crate) fn fs_read_bytes(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| fs::read(p).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(data) => {
            let payload = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(data)));
            ok(rt, payload)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_write_bytes(rt: &mut Runtime, path: Value, data: Value) -> Value {
    let res = read_str(rt, path)
        .and_then(|p| read_bytes(rt, data).map(|b| (p, b)))
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|(p, b)| fs::write(p, b).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_read_dir(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| {
            let mut entries = Vec::new();
            for entry in fs::read_dir(p).map_err(|e| (fs_err_code(&e), e.to_string()))? {
                let entry = entry.map_err(|e| (fs_err_code(&e), e.to_string()))?;
                let name = entry.file_name().to_string_lossy().into_owned();
                let kind = entry.file_type().map(|ft| file_kind_tag(&ft)).unwrap_or(3);
                entries.push((name, kind));
            }
            entries.sort_by(|a, b| a.0.cmp(&b.0));
            Ok(entries)
        });
    match res {
        Ok(entries) => {
            let arr = rt.gc.alloc(Object::Array(Vec::new()));
            rt.gc.pin(arr);
            for (name, kind) in entries {
                let nv = rt.gc.alloc(Object::Str(RtStr::new(name)));
                rt.gc.pin(nv);
                let kv = rt.gc.int_i64(kind);
                rt.gc.pin(kv);
                let tup = rt.gc.alloc(Object::Tuple(vec![nv, kv]));
                rt.gc.unpin(kv);
                rt.gc.unpin(nv);
                if let Some(ObjMut::Array(items)) = rt.gc.object_mut(arr) {
                    items.push(tup);
                }
            }
            let out = ok(rt, arr);
            rt.gc.unpin(arr);
            out
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_metadata(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| {
            let meta = fs::metadata(p).map_err(|e| (fs_err_code(&e), e.to_string()))?;
            let kind = file_kind_tag(&meta.file_type());
            let size = i64::try_from(meta.len()).unwrap_or(i64::MAX);
            let readonly = meta.permissions().readonly();
            let modified_ms = meta
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .and_then(|d| i64::try_from(d.as_millis()).ok())
                .unwrap_or(0);
            Ok((kind, size, readonly, modified_ms))
        });
    match res {
        Ok((kind, size, readonly, modified_ms)) => {
            let kv = rt.gc.int_i64(kind);
            rt.gc.pin(kv);
            let sv = rt.gc.int_i64(size);
            rt.gc.pin(sv);
            let rv = Value::boolean(readonly);
            let mv = rt.gc.int_i64(modified_ms);
            rt.gc.pin(mv);
            let tup = rt.gc.alloc(Object::Tuple(vec![kv, sv, rv, mv]));
            rt.gc.unpin(mv);
            rt.gc.unpin(sv);
            rt.gc.unpin(kv);
            ok(rt, tup)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_canonicalize(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| fs::canonicalize(p).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(canon) => {
            let payload = rt.gc.alloc(Object::Str(RtStr::new(
                canon.to_string_lossy().into_owned(),
            )));
            ok(rt, payload)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_create_dir_all(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| fs::create_dir_all(p).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_remove_file(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| fs::remove_file(p).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_remove_dir_all(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| fs::remove_dir_all(p).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_rename(rt: &mut Runtime, from: Value, to: Value) -> Value {
    let res = read_str(rt, from)
        .and_then(|f| read_str(rt, to).map(|t| (f, t)))
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|(f, t)| fs::rename(f, t).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_make_temp_dir(rt: &mut Runtime, prefix: Value) -> Value {
    let Ok(prefix) = read_str(rt, prefix) else {
        return err_code_str(rt, 6, "expected str prefix".into());
    };
    let base = std::env::temp_dir();
    let pid = std::process::id();
    for _ in 0..1024 {
        let seq = TEMP_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let candidate = base.join(format!("{prefix}{pid}-{seq}"));
        match fs::create_dir(&candidate) {
            Ok(()) => {
                let payload = rt.gc.alloc(Object::Str(RtStr::new(
                    candidate.to_string_lossy().into_owned(),
                )));
                return ok(rt, payload);
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return err_code_str(rt, fs_err_code(&e), e.to_string()),
        }
    }
    err_code_str(
        rt,
        2,
        "failed to allocate unique temporary directory".into(),
    )
}

pub(crate) fn fs_read_link(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| fs::read_link(p).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(target) => {
            let payload = rt.gc.alloc(Object::Str(RtStr::new(
                target.to_string_lossy().into_owned(),
            )));
            ok(rt, payload)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_symlink(rt: &mut Runtime, target: Value, link: Value) -> Value {
    let res = read_str(rt, target)
        .and_then(|t| read_str(rt, link).map(|l| (t, l)))
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|(t, l)| {
            #[cfg(unix)]
            {
                std::os::unix::fs::symlink(t, l).map_err(|e| (fs_err_code(&e), e.to_string()))
            }
            #[cfg(not(unix))]
            {
                let _ = (t, l);
                Err((8i64, "Fs::symlink is only supported on Unix".to_owned()))
            }
        });
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_sync(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| {
            #[cfg(unix)]
            {
                fs::File::open(p)
                    .and_then(|f| f.sync_all())
                    .map_err(|e| (fs_err_code(&e), e.to_string()))
            }
            #[cfg(not(unix))]
            {
                let meta = fs::metadata(&p).map_err(|e| (fs_err_code(&e), e.to_string()))?;
                if meta.is_dir() {
                    Ok(())
                } else {
                    fs::OpenOptions::new()
                        .write(true)
                        .open(&p)
                        .and_then(|f| f.sync_all())
                        .map_err(|e| (fs_err_code(&e), e.to_string()))
                }
            }
        });
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_set_mode(rt: &mut Runtime, path: Value, mode: Value) -> Value {
    let parsed = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| {
            let m = rt
                .gc
                .integer(mode)
                .and_then(|n| n.to_u32())
                .ok_or_else(|| (6i64, "expected U32 permission mode".to_owned()))?;
            Ok((p, m))
        });
    let res = parsed.and_then(|(p, m)| {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            fs::set_permissions(p, fs::Permissions::from_mode(m))
                .map_err(|e| (fs_err_code(&e), e.to_string()))
        }
        #[cfg(not(unix))]
        {
            let mut perms = fs::metadata(&p)
                .map_err(|e| (fs_err_code(&e), e.to_string()))?
                .permissions();
            perms.set_readonly((m & 0o222) == 0);
            fs::set_permissions(p, perms).map_err(|e| (fs_err_code(&e), e.to_string()))
        }
    });
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

fn encode_metadata(rt: &mut Runtime, meta: &fs::Metadata) -> Value {
    let kind = file_kind_tag(&meta.file_type());
    let size = i64::try_from(meta.len()).unwrap_or(i64::MAX);
    let readonly = meta.permissions().readonly();
    let modified_ms = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .and_then(|d| i64::try_from(d.as_millis()).ok())
        .unwrap_or(0);
    let kv = rt.gc.int_i64(kind);
    rt.gc.pin(kv);
    let sv = rt.gc.int_i64(size);
    rt.gc.pin(sv);
    let rv = Value::boolean(readonly);
    let mv = rt.gc.int_i64(modified_ms);
    rt.gc.pin(mv);
    let tup = rt.gc.alloc(Object::Tuple(vec![kv, sv, rv, mv]));
    rt.gc.unpin(mv);
    rt.gc.unpin(sv);
    rt.gc.unpin(kv);
    ok(rt, tup)
}

pub(crate) fn fs_symlink_metadata(rt: &mut Runtime, path: Value) -> Value {
    let res = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| fs::symlink_metadata(p).map_err(|e| (fs_err_code(&e), e.to_string())));
    match res {
        Ok(meta) => encode_metadata(rt, &meta),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

fn lookup_file(rt: &Runtime, handle: Value) -> Result<Arc<Mutex<ManagedFile>>, (i64, String)> {
    let id = rt
        .gc
        .integer(handle)
        .and_then(|n| n.to_u64())
        .ok_or_else(|| (6i64, "invalid file handle".to_owned()))?;
    let guard = rt
        .gc
        .shared
        .files
        .lock()
        .map_err(|_| (99i64, "file table lock poisoned".to_owned()))?;
    guard
        .get(id)
        .ok_or_else(|| (6i64, "file handle is closed or invalid".to_owned()))
}

pub(crate) fn fs_file_open(rt: &mut Runtime, path: Value, flags_val: Value) -> Value {
    let parsed = read_str(rt, path)
        .map_err(|m| (6i64, m.to_owned()))
        .and_then(|p| {
            let flags = rt
                .gc
                .integer(flags_val)
                .and_then(|n| n.to_u32())
                .ok_or_else(|| (6i64, "expected U32 file open flags".to_owned()))?;
            Ok((p, flags))
        });
    let res = parsed.and_then(|(p, flags)| {
        let mut opts = fs::OpenOptions::new();
        opts.read((flags & 1) != 0);
        opts.write((flags & 2) != 0);
        opts.create((flags & 4) != 0);
        opts.create_new((flags & 8) != 0);
        opts.truncate((flags & 16) != 0);
        opts.append((flags & 32) != 0);
        let file = opts
            .open(&p)
            .map_err(|e| (fs_err_code(&e), e.to_string()))?;
        let mut guard = rt
            .gc
            .shared
            .files
            .lock()
            .map_err(|_| (99i64, "file table lock poisoned".to_owned()))?;
        Ok(guard.insert(file))
    });
    match res {
        Ok(id) => {
            let hv = rt.gc.int_u64(id);
            ok(rt, hv)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

const MAX_FILE_READ_CHUNK: usize = 4 * 1024 * 1024;

pub(crate) fn fs_file_read_chunk(rt: &mut Runtime, handle: Value, max_bytes: Value) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let max_n = rt
            .gc
            .integer(max_bytes)
            .and_then(|n| n.to_usize())
            .ok_or_else(|| (6i64, "invalid max_bytes".to_owned()))?;
        let cap = max_n.min(MAX_FILE_READ_CHUNK);
        if cap == 0 {
            return Ok(Vec::new());
        }
        let mut buf = vec![0u8; cap];
        let mut entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        let n = entry
            .file
            .read(&mut buf)
            .map_err(|e| (fs_err_code(&e), e.to_string()))?;
        buf.truncate(n);
        Ok(buf)
    });
    match res {
        Ok(buf) => {
            let payload = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(buf)));
            ok(rt, payload)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_read_at(
    rt: &mut Runtime,
    handle: Value,
    file_offset: Value,
    max_bytes: Value,
) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let off = rt
            .gc
            .integer(file_offset)
            .and_then(|n| n.to_u64())
            .ok_or_else(|| (6i64, "invalid file_offset".to_owned()))?;
        let max_n = rt
            .gc
            .integer(max_bytes)
            .and_then(|n| n.to_usize())
            .ok_or_else(|| (6i64, "invalid max_bytes".to_owned()))?;
        let cap = max_n.min(MAX_FILE_READ_CHUNK);
        if cap == 0 {
            return Ok(Vec::new());
        }
        let mut buf = vec![0u8; cap];
        let mut entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        let n = read_file_at_no_cursor(&mut entry.file, &mut buf, off)
            .map_err(|e| (fs_err_code(&e), e.to_string()))?;
        buf.truncate(n);
        Ok(buf)
    });
    match res {
        Ok(buf) => {
            let payload = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(buf)));
            ok(rt, payload)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

fn read_file_at_no_cursor(file: &mut fs::File, buf: &mut [u8], off: u64) -> std::io::Result<usize> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt as _;
        file.read_at(buf, off)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt as _;
        let saved = file.stream_position()?;
        let res = file.seek_read(buf, off);
        let _ = file.seek(SeekFrom::Start(saved));
        res
    }
    #[cfg(not(any(unix, windows)))]
    {
        let saved = file.stream_position()?;
        let res = file.seek(SeekFrom::Start(off)).and_then(|_| file.read(buf));
        let _ = file.seek(SeekFrom::Start(saved));
        res
    }
}

fn write_file_at_no_cursor(file: &mut fs::File, data: &[u8], off: u64) -> std::io::Result<usize> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::FileExt as _;
        file.write_at(data, off)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::FileExt as _;
        let saved = file.stream_position()?;
        let res = file.seek_write(data, off);
        let _ = file.seek(SeekFrom::Start(saved));
        res
    }
    #[cfg(not(any(unix, windows)))]
    {
        let saved = file.stream_position()?;
        let res = file
            .seek(SeekFrom::Start(off))
            .and_then(|_| file.write(data));
        let _ = file.seek(SeekFrom::Start(saved));
        res
    }
}

pub(crate) fn fs_file_write_chunk(rt: &mut Runtime, handle: Value, data: Value) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let bytes = read_bytes(rt, data).map_err(|m| (6i64, m.to_owned()))?;
        if bytes.is_empty() {
            return Ok(0usize);
        }
        let mut entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        entry
            .file
            .write(&bytes)
            .map_err(|e| (fs_err_code(&e), e.to_string()))
    });
    match res {
        Ok(n) => {
            let nv = rt.gc.int_i64(i64::try_from(n).unwrap_or(i64::MAX));
            ok(rt, nv)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_write_at(
    rt: &mut Runtime,
    handle: Value,
    file_offset: Value,
    data: Value,
) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let off = rt
            .gc
            .integer(file_offset)
            .and_then(|n| n.to_u64())
            .ok_or_else(|| (6i64, "invalid file_offset".to_owned()))?;
        let bytes = read_bytes(rt, data).map_err(|m| (6i64, m.to_owned()))?;
        if bytes.is_empty() {
            return Ok(0usize);
        }
        let mut entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        write_file_at_no_cursor(&mut entry.file, &bytes, off)
            .map_err(|e| (fs_err_code(&e), e.to_string()))
    });
    match res {
        Ok(n) => {
            let nv = rt.gc.int_i64(i64::try_from(n).unwrap_or(i64::MAX));
            ok(rt, nv)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_seek(rt: &mut Runtime, handle: Value, whence: Value, offset: Value) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let w = rt
            .gc
            .integer(whence)
            .and_then(|n| n.to_i64())
            .ok_or_else(|| (6i64, "invalid seek whence".to_owned()))?;
        let off = rt
            .gc
            .integer(offset)
            .and_then(|n| n.to_i64())
            .ok_or_else(|| (6i64, "invalid seek offset".to_owned()))?;
        let pos = match w {
            0 => {
                let u = u64::try_from(off).map_err(|_| {
                    (
                        6i64,
                        "SeekFrom::Start offset must be non-negative".to_owned(),
                    )
                })?;
                SeekFrom::Start(u)
            }
            1 => SeekFrom::Current(off),
            2 => SeekFrom::End(off),
            _ => return Err((6i64, "invalid seek whence".to_owned())),
        };
        let mut entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        entry
            .file
            .seek(pos)
            .map_err(|e| (fs_err_code(&e), e.to_string()))
    });
    match res {
        Ok(new_pos) => {
            let nv = rt
                .gc
                .int_i64(i64::try_from(new_pos).unwrap_or(lang_abi::value::SMALL_INT_MAX));
            ok(rt, nv)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_set_len(rt: &mut Runtime, handle: Value, size: Value) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let len = rt
            .gc
            .integer(size)
            .and_then(|n| n.to_u64())
            .ok_or_else(|| (6i64, "invalid file size".to_owned()))?;
        let entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        entry
            .file
            .set_len(len)
            .map_err(|e| (fs_err_code(&e), e.to_string()))
    });
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_flush(rt: &mut Runtime, handle: Value) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let mut entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        entry
            .file
            .flush()
            .map_err(|e| (fs_err_code(&e), e.to_string()))
    });
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_sync(rt: &mut Runtime, handle: Value) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        entry
            .file
            .sync_all()
            .map_err(|e| (fs_err_code(&e), e.to_string()))
    });
    match res {
        Ok(()) => ok(rt, Value::UNIT),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_metadata(rt: &mut Runtime, handle: Value) -> Value {
    let res = lookup_file(rt, handle).and_then(|arc| {
        let entry = arc
            .lock()
            .map_err(|_| (99i64, "file lock poisoned".to_owned()))?;
        entry
            .file
            .metadata()
            .map_err(|e| (fs_err_code(&e), e.to_string()))
    });
    match res {
        Ok(meta) => encode_metadata(rt, &meta),
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn fs_file_close(rt: &mut Runtime, handle: Value) -> Value {
    if let Some(id) = rt.gc.integer(handle).and_then(|n| n.to_u64())
        && let Ok(mut guard) = rt.gc.shared.files.lock()
    {
        let _ = guard.remove(id);
    }
    Value::UNIT
}

// ---------------------------------------------------------------------------
// Process
// ---------------------------------------------------------------------------

#[cfg(unix)]
fn status_parts(status: ExitStatus) -> (i64, Option<i64>) {
    use std::os::unix::process::ExitStatusExt as _;
    if let Some(code) = status.code() {
        (i64::from(code), None)
    } else if let Some(sig) = status.signal() {
        (-i64::from(sig), Some(i64::from(sig)))
    } else {
        (1, None)
    }
}

#[cfg(not(unix))]
fn status_parts(status: ExitStatus) -> (i64, Option<i64>) {
    (i64::from(status.code().unwrap_or(1)), None)
}

fn spawn_managed(
    program: &str,
    args: &[String],
    cwd: Option<&str>,
    env: &[(String, String)],
    clear_env: bool,
    stdin_bytes: &[u8],
) -> Result<ManagedChild, (i64, String)> {
    let mut cmd = Command::new(program);
    cmd.args(args);
    if let Some(dir) = cwd {
        cmd.current_dir(Path::new(dir));
    }
    if clear_env {
        cmd.env_clear();
    }
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.stdout(Stdio::piped());
    cmd.stderr(Stdio::piped());
    if stdin_bytes.is_empty() {
        cmd.stdin(Stdio::null());
    } else {
        cmd.stdin(Stdio::piped());
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| (proc_err_code(&e), e.to_string()))?;
    if !stdin_bytes.is_empty()
        && let Some(mut stdin) = child.stdin.take()
    {
        let owned = stdin_bytes.to_vec();
        thread::spawn(move || {
            let _ = stdin.write_all(&owned);
        });
    }
    let stdout_thread = child.stdout.take().map(|mut out| {
        thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = out.read_to_end(&mut buf);
            buf
        })
    });
    let stderr_thread = child.stderr.take().map(|mut err| {
        thread::spawn(move || {
            let mut buf = Vec::new();
            let _ = err.read_to_end(&mut buf);
            buf
        })
    });
    Ok(ManagedChild {
        child,
        stdout_thread,
        stderr_thread,
    })
}

fn finish_managed(
    mut managed: ManagedChild,
    status: ExitStatus,
    timed_out: bool,
) -> (i64, Option<i64>, bool, Vec<u8>, Vec<u8>) {
    let stdout = managed
        .stdout_thread
        .take()
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    let stderr = managed
        .stderr_thread
        .take()
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    let (code, sig) = status_parts(status);
    (code, sig, timed_out, stdout, stderr)
}

type ProcOutcome = (i64, Option<i64>, bool, Vec<u8>, Vec<u8>);

fn wait_managed(
    mut managed: ManagedChild,
    timeout_ms: Option<u64>,
) -> Result<ProcOutcome, (i64, String)> {
    if let Some(limit_ms) = timeout_ms {
        let deadline = Instant::now() + Duration::from_millis(limit_ms);
        loop {
            match managed
                .child
                .try_wait()
                .map_err(|e| (proc_err_code(&e), e.to_string()))?
            {
                Some(status) => return Ok(finish_managed(managed, status, false)),
                None => {
                    if Instant::now() >= deadline {
                        let _ = managed.child.kill();
                        let status = managed
                            .child
                            .wait()
                            .map_err(|e| (proc_err_code(&e), e.to_string()))?;
                        return Ok(finish_managed(managed, status, true));
                    }
                    thread::sleep(Duration::from_millis(2));
                }
            }
        }
    }
    let status = managed
        .child
        .wait()
        .map_err(|e| (proc_err_code(&e), e.to_string()))?;
    Ok(finish_managed(managed, status, false))
}

fn alloc_output_tuple(
    rt: &mut Runtime,
    (code, sig, timed_out, stdout, stderr): ProcOutcome,
) -> Value {
    let code_v = rt.gc.int_i64(code);
    rt.gc.pin(code_v);
    let sig_v = {
        let inner = sig.map(|s| rt.gc.int_i64(s));
        if let Some(v) = inner {
            rt.gc.pin(v);
        }
        let opt = text::option(&mut rt.gc, inner);
        if let Some(v) = inner {
            rt.gc.unpin(v);
        }
        opt
    };
    rt.gc.pin(sig_v);
    let to_v = Value::boolean(timed_out);
    let out_v = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(stdout)));
    rt.gc.pin(out_v);
    let err_v = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(stderr)));
    rt.gc.pin(err_v);
    let tup = rt
        .gc
        .alloc(Object::Tuple(vec![code_v, sig_v, to_v, out_v, err_v]));
    rt.gc.unpin(err_v);
    rt.gc.unpin(out_v);
    rt.gc.unpin(sig_v);
    rt.gc.unpin(code_v);
    tup
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn proc_run(
    rt: &mut Runtime,
    program: Value,
    args: Value,
    cwd: Value,
    env: Value,
    clear_env: Value,
    stdin: Value,
    timeout_ms: Value,
) -> Value {
    let parsed = (|| -> Result<_, &'static str> {
        let prog = read_str(rt, program)?;
        let args = read_str_array(rt, args)?;
        let cwd = read_opt_str(rt, cwd)?;
        let env = read_str_map(rt, env)?;
        let clear_env = clear_env.as_bool().ok_or("expected bool")?;
        let stdin = read_bytes(rt, stdin)?;
        let timeout_ms = read_opt_u64(rt, timeout_ms)?;
        Ok((prog, args, cwd, env, clear_env, stdin, timeout_ms))
    })();
    let (prog, args, cwd, env, clear_env, stdin, timeout_ms) = match parsed {
        Ok(v) => v,
        Err(msg) => return err_code_str(rt, 2, msg.into()),
    };
    match spawn_managed(&prog, &args, cwd.as_deref(), &env, clear_env, &stdin)
        .and_then(|managed| wait_managed(managed, timeout_ms))
    {
        Ok(result) => {
            let tup = alloc_output_tuple(rt, result);
            ok(rt, tup)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn proc_exit(rt: &mut Runtime, code: Value) -> Value {
    let exit_code = rt.gc.integer(code).and_then(|n| n.to_i32()).unwrap_or(1);
    rt.begin_exit(exit_code);
    Value::UNIT
}

pub(crate) fn proc_spawn(
    rt: &mut Runtime,
    program: Value,
    args: Value,
    cwd: Value,
    env: Value,
    clear_env: Value,
    stdin: Value,
) -> Value {
    let parsed = (|| -> Result<_, &'static str> {
        let prog = read_str(rt, program)?;
        let args = read_str_array(rt, args)?;
        let cwd = read_opt_str(rt, cwd)?;
        let env = read_str_map(rt, env)?;
        let clear_env = clear_env.as_bool().ok_or("expected bool")?;
        let stdin = read_bytes(rt, stdin)?;
        Ok((prog, args, cwd, env, clear_env, stdin))
    })();
    let (prog, args, cwd, env, clear_env, stdin) = match parsed {
        Ok(v) => v,
        Err(msg) => return err_code_str(rt, 2, msg.into()),
    };
    match spawn_managed(&prog, &args, cwd.as_deref(), &env, clear_env, &stdin) {
        Ok(managed) => {
            rt.procs.next_id += 1;
            let id = rt.procs.next_id;
            rt.procs.children.insert(id, managed);
            let id_v = rt.gc.int_i64(i64::try_from(id).unwrap_or(i64::MAX));
            ok(rt, id_v)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn proc_wait(rt: &mut Runtime, handle: Value, timeout_ms: Value) -> Value {
    let Some(id) = rt.gc.integer(handle).and_then(|n| n.to_u64()) else {
        return err_code_str(rt, 3, "invalid process handle".into());
    };
    let timeout_ms = match read_opt_u64(rt, timeout_ms) {
        Ok(v) => v,
        Err(msg) => return err_code_str(rt, 2, msg.into()),
    };
    let Some(managed) = rt.procs.children.remove(&id) else {
        return err_code_str(rt, 3, "process handle already closed".into());
    };
    match wait_managed(managed, timeout_ms) {
        Ok(result) => {
            let tup = alloc_output_tuple(rt, result);
            ok(rt, tup)
        }
        Err((c, m)) => err_code_str(rt, c, m),
    }
}

pub(crate) fn proc_try_wait(rt: &mut Runtime, handle: Value) -> Value {
    let Some(id) = rt.gc.integer(handle).and_then(|n| n.to_u64()) else {
        return err_code_str(rt, 3, "invalid process handle".into());
    };
    let Some(managed) = rt.procs.children.get_mut(&id) else {
        return err_code_str(rt, 3, "process handle already closed".into());
    };
    match managed.child.try_wait() {
        Ok(Some(status)) => {
            let Some(owned) = rt.procs.children.remove(&id) else {
                return err_code_str(rt, 3, "process handle already closed".into());
            };
            let tup = alloc_output_tuple(rt, finish_managed(owned, status, false));
            rt.gc.pin(tup);
            let some = text::option(&mut rt.gc, Some(tup));
            rt.gc.unpin(tup);
            ok(rt, some)
        }
        Ok(None) => {
            let none = text::option(&mut rt.gc, None);
            ok(rt, none)
        }
        Err(e) => err_code_str(rt, proc_err_code(&e), e.to_string()),
    }
}

pub(crate) fn proc_kill(rt: &mut Runtime, handle: Value) -> Value {
    let Some(id) = rt.gc.integer(handle).and_then(|n| n.to_u64()) else {
        return err_code_str(rt, 3, "invalid process handle".into());
    };
    let Some(mut managed) = rt.procs.children.remove(&id) else {
        return ok(rt, Value::UNIT);
    };
    let _ = managed.child.kill();
    let _ = managed.child.wait();
    ok(rt, Value::UNIT)
}

pub(crate) fn proc_spawn_piped(
    rt: &mut Runtime,
    program: Value,
    args: Value,
    cwd: Value,
    env: Value,
    clear_env: Value,
    pipe_flags: Value,
) -> Value {
    let parsed = (|| -> Result<_, &'static str> {
        let prog = read_str(rt, program)?;
        let args = read_str_array(rt, args)?;
        let cwd = read_opt_str(rt, cwd)?;
        let env = read_str_map(rt, env)?;
        let clear_env = clear_env.as_bool().ok_or("expected bool")?;
        let flags = pipe_flags.small_int().ok_or("expected I32 pipe_flags")? as i32;
        Ok((prog, args, cwd, env, clear_env, flags))
    })();
    let (prog, args, cwd, env, clear_env, flags) = match parsed {
        Ok(v) => v,
        Err(msg) => return err_code_str(rt, 2, msg.into()),
    };
    #[cfg(unix)]
    {
        use std::os::fd::IntoRawFd;
        let mut cmd = Command::new(&prog);
        cmd.args(&args);
        if let Some(dir) = cwd.as_deref() {
            cmd.current_dir(Path::new(dir));
        }
        if clear_env {
            cmd.env_clear();
        }
        for (k, v) in &env {
            cmd.env(k, v);
        }
        cmd.stdin(if (flags & 1) != 0 {
            Stdio::piped()
        } else {
            Stdio::null()
        });
        cmd.stdout(if (flags & 2) != 0 {
            Stdio::piped()
        } else {
            Stdio::null()
        });
        cmd.stderr(if (flags & 4) != 0 {
            Stdio::piped()
        } else {
            Stdio::null()
        });
        let mut child = match cmd.spawn() {
            Ok(c) => c,
            Err(e) => return err_code_str(rt, proc_err_code(&e), e.to_string()),
        };
        let in_fd = child.stdin.take().map(IntoRawFd::into_raw_fd);
        let out_fd = child.stdout.take().map(IntoRawFd::into_raw_fd);
        let err_fd = child.stderr.take().map(IntoRawFd::into_raw_fd);
        rt.procs.next_id += 1;
        let id = rt.procs.next_id;
        rt.procs.children.insert(
            id,
            ManagedChild {
                child,
                stdout_thread: None,
                stderr_thread: None,
            },
        );
        let id_v = rt.gc.int_i64(i64::try_from(id).unwrap_or(i64::MAX));
        rt.gc.pin(id_v);
        let mk_opt_fd = |rt: &mut Runtime, fd: Option<i32>| -> Value {
            let inner = fd.map(|f| rt.gc.int_i64(i64::from(f)));
            text::option(&mut rt.gc, inner)
        };
        let in_v = mk_opt_fd(rt, in_fd);
        rt.gc.pin(in_v);
        let out_v = mk_opt_fd(rt, out_fd);
        rt.gc.pin(out_v);
        let err_v = mk_opt_fd(rt, err_fd);
        rt.gc.pin(err_v);
        let tup = rt.gc.alloc(Object::Tuple(vec![id_v, in_v, out_v, err_v]));
        rt.gc.unpin(err_v);
        rt.gc.unpin(out_v);
        rt.gc.unpin(in_v);
        rt.gc.unpin(id_v);
        ok(rt, tup)
    }
    #[cfg(not(unix))]
    {
        let _ = (prog, args, cwd, env, clear_env, flags);
        err_code_str(
            rt,
            5,
            "Process::spawn_piped is only supported on Unix".into(),
        )
    }
}

pub(crate) fn proc_exec(
    rt: &mut Runtime,
    program: Value,
    args: Value,
    cwd: Value,
    env: Value,
    clear_env: Value,
) -> Value {
    let parsed = (|| -> Result<_, &'static str> {
        let prog = read_str(rt, program)?;
        let args = read_str_array(rt, args)?;
        let cwd = read_opt_str(rt, cwd)?;
        let env = read_str_map(rt, env)?;
        let clear_env = clear_env.as_bool().ok_or("expected bool")?;
        Ok((prog, args, cwd, env, clear_env))
    })();
    let (prog, args, cwd, env, clear_env) = match parsed {
        Ok(v) => v,
        Err(msg) => return err_code_str(rt, 2, msg.into()),
    };
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt as _;
        let mut cmd = Command::new(&prog);
        cmd.args(&args);
        if let Some(dir) = cwd.as_deref() {
            cmd.current_dir(Path::new(dir));
        }
        if clear_env {
            cmd.env_clear();
        }
        for (k, v) in &env {
            cmd.env(k, v);
        }
        let err = cmd.exec();
        err_code_str(rt, proc_err_code(&err), err.to_string())
    }
    #[cfg(not(unix))]
    {
        let _ = (prog, args, cwd, env, clear_env);
        err_code_str(rt, 5, "Process::exec is only supported on Unix".into())
    }
}

#[cfg(all(unix, not(miri)))]
#[allow(
    unsafe_code,
    reason = "async-signal-safe self-pipe for Process::Signal"
)]
mod unix_signal {
    use std::sync::{
        Mutex, OnceLock,
        atomic::{AtomicI32, Ordering},
    };

    #[cfg(target_os = "macos")]
    const SIG_NUMS: [i32; 5] = [2, 15, 1, 30, 31];
    #[cfg(not(target_os = "macos"))]
    const SIG_NUMS: [i32; 5] = [2, 15, 1, 10, 12];

    const F_GETFD: i32 = 1;
    const F_SETFD: i32 = 2;
    const F_GETFL: i32 = 3;
    const F_SETFL: i32 = 4;
    const FD_CLOEXEC: i32 = 1;
    #[cfg(target_os = "macos")]
    const O_NONBLOCK: i32 = 0x0004;
    #[cfg(not(target_os = "macos"))]
    const O_NONBLOCK: i32 = 0x0800;

    unsafe extern "C" {
        fn pipe(fds: *mut i32) -> i32;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn read(fd: i32, buf: *mut std::ffi::c_void, count: usize) -> isize;
        fn write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
        fn signal(sig: i32, handler: usize) -> usize;
        #[cfg(target_os = "macos")]
        fn __error() -> *mut i32;
        #[cfg(not(target_os = "macos"))]
        fn __errno_location() -> *mut i32;
    }

    #[inline]
    unsafe fn errno_ptr() -> *mut i32 {
        #[cfg(target_os = "macos")]
        // SAFETY: macOS libc thread-local errno accessor.
        unsafe {
            __error()
        }
        #[cfg(not(target_os = "macos"))]
        // SAFETY: Linux/POSIX libc thread-local errno accessor.
        unsafe {
            __errno_location()
        }
    }

    static SIG_WRITE_FD: AtomicI32 = AtomicI32::new(-1);
    static SIG_PIPE: OnceLock<(i32, i32)> = OnceLock::new();
    static SIG_STATE: OnceLock<Mutex<SignalState>> = OnceLock::new();

    struct SignalState {
        refcount: usize,
        saved_handlers: [usize; 5],
        pending: [u64; 5],
        next_token: i32,
    }

    extern "C" fn ril_signal_handler(signum: i32) {
        let wfd = SIG_WRITE_FD.load(Ordering::Relaxed);
        if wfd < 0 {
            return;
        }
        let Some(code) = SIG_NUMS.iter().position(|&s| s == signum).map(|i| i as u8) else {
            return;
        };
        // SAFETY: save & restore thread-local errno around async-signal-safe `write(2)`.
        unsafe {
            let eptr = errno_ptr();
            let saved_errno = *eptr;
            let _ = write(wfd, (&raw const code).cast(), 1);
            *eptr = saved_errno;
        }
    }

    pub(super) fn read_fd() -> i32 {
        SIG_PIPE
            .get_or_init(|| {
                let mut fds = [-1i32; 2];
                // SAFETY: `fds` is a valid 2-element array for POSIX `pipe(2)`.
                if unsafe { pipe(fds.as_mut_ptr()) } == 0 {
                    for fd in fds {
                        // SAFETY: set `FD_CLOEXEC` and `O_NONBLOCK` on both self-pipe ends.
                        unsafe {
                            let fd_fl = fcntl(fd, F_GETFD);
                            if fd_fl >= 0 {
                                let _ = fcntl(fd, F_SETFD, fd_fl | FD_CLOEXEC);
                            }
                            let fl = fcntl(fd, F_GETFL);
                            if fl >= 0 {
                                let _ = fcntl(fd, F_SETFL, fl | O_NONBLOCK);
                            }
                        }
                    }
                    SIG_WRITE_FD.store(fds[1], Ordering::Release);
                }
                (fds[0], fds[1])
            })
            .0
    }

    fn state() -> &'static Mutex<SignalState> {
        SIG_STATE.get_or_init(|| {
            Mutex::new(SignalState {
                refcount: 0,
                saved_handlers: [0; 5],
                pending: [0; 5],
                next_token: 1,
            })
        })
    }

    pub(super) fn enter() -> i32 {
        let _rfd = read_fd();
        let Ok(mut st) = state().lock() else {
            return 0;
        };
        if st.refcount == 0 {
            st.pending = [0; 5];
            let handler_addr = ril_signal_handler as *const () as usize;
            for (idx, &sig) in SIG_NUMS.iter().enumerate() {
                // SAFETY: installs async-signal-safe self-pipe handler and records prior handler.
                let prev = unsafe { signal(sig, handler_addr) };
                if let Some(slot) = st.saved_handlers.get_mut(idx) {
                    *slot = prev;
                }
            }
        }
        st.refcount += 1;
        let tok = st.next_token;
        st.next_token = st.next_token.wrapping_add(1).max(1);
        tok
    }

    pub(super) fn exit() {
        let Ok(mut st) = state().lock() else {
            return;
        };
        if st.refcount == 0 {
            return;
        }
        st.refcount -= 1;
        if st.refcount == 0 {
            for (idx, &sig) in SIG_NUMS.iter().enumerate() {
                let prev = st.saved_handlers.get(idx).copied().unwrap_or(0);
                // SAFETY: restores the prior signal disposition recorded on `enter`.
                unsafe {
                    let _ = signal(sig, prev);
                }
            }
            st.pending = [0; 5];
            // Drain any leftover bytes in the self-pipe.
            let rfd = read_fd();
            if rfd >= 0 {
                let mut tmp = [0u8; 64];
                // SAFETY: non-blocking drain of `rfd`.
                while unsafe { read(rfd, tmp.as_mut_ptr().cast(), tmp.len()) } > 0 {}
            }
        }
    }

    /// Drains all currently queued self-pipe bytes into `state.pending`, returning `(consumed_target, drained_any)`.
    pub(super) fn drain_and_try_take(code: usize) -> (bool, bool) {
        let rfd = read_fd();
        let mut buf = [0u8; 64];
        let mut drained_any = false;
        let Ok(mut st) = state().lock() else {
            return (false, false);
        };
        if rfd >= 0 {
            loop {
                // SAFETY: non-blocking read from self-pipe `rfd`.
                let n = unsafe { read(rfd, buf.as_mut_ptr().cast(), buf.len()) };
                if n <= 0 {
                    break;
                }
                drained_any = true;
                for &b in buf.get(..n as usize).unwrap_or(&[]) {
                    if let Some(slot) = st.pending.get_mut(usize::from(b)) {
                        *slot = slot.saturating_add(1);
                    }
                }
            }
        }
        if let Some(slot) = st.pending.get_mut(code)
            && *slot > 0
        {
            *slot -= 1;
            return (true, drained_any);
        }
        (false, drained_any)
    }
}

pub(crate) fn proc_signal_enter(rt: &mut Runtime) -> Value {
    #[cfg(all(unix, not(miri)))]
    {
        rt.gc.int_i64(i64::from(unix_signal::enter()))
    }
    #[cfg(any(not(unix), miri))]
    {
        rt.gc.int_i64(0)
    }
}

pub(crate) fn proc_signal_wait(rt: &mut Runtime, code_val: Value) -> Value {
    let code = code_val.small_int().unwrap_or(-1);
    if !(0..=4).contains(&code) {
        rt.raise("invalid Process::Sig code");
        return Value::UNIT;
    }
    #[cfg(all(unix, not(miri)))]
    {
        let rfd = unix_signal::read_fd();
        if rfd < 0 {
            rt.raise("Process::Signal self-pipe unavailable");
            return Value::UNIT;
        }
        loop {
            let (took, drained_any) = unix_signal::drain_and_try_take(code as usize);
            if drained_any {
                crate::conc::wake_fd_waiters_for(rt, rfd);
            }
            if took {
                return Value::UNIT;
            }
            if !crate::conc::is_in_host_fiber(rt) {
                rt.raise("Process::signal_host requires Task::host");
                return Value::UNIT;
            }
            if crate::conc::yield_wait_fd(rt, rfd, 1) {
                return Value::UNIT;
            }
        }
    }
    #[cfg(any(not(unix), miri))]
    {
        let _ = code;
        rt.raise("Process::signal_host is only supported on Unix");
        Value::UNIT
    }
}

pub(crate) fn proc_signal_exit(_rt: &mut Runtime, _token: Value) {
    #[cfg(all(unix, not(miri)))]
    {
        unix_signal::exit();
    }
}

fn read_u16(rt: &Runtime, value: Value) -> Result<u16, &'static str> {
    rt.gc
        .integer(value)
        .and_then(|n| n.to_u16())
        .ok_or("expected U16 port")
}

fn read_u64(rt: &Runtime, value: Value) -> Result<u64, &'static str> {
    rt.gc
        .integer(value)
        .and_then(|n| n.to_u64())
        .ok_or("expected U64 handle id")
}

const NET_ERR_CONNECTION_REFUSED: i64 = 0;
const NET_ERR_CONNECTION_RESET: i64 = 1;
const NET_ERR_BROKEN_PIPE: i64 = 2;
const NET_ERR_ADDR_IN_USE: i64 = 3;
const NET_ERR_ADDR_NOT_AVAILABLE: i64 = 4;
const NET_ERR_NOT_FOUND: i64 = 5;
const NET_ERR_TIMED_OUT: i64 = 6;
const NET_ERR_PERMISSION_DENIED: i64 = 7;
const NET_ERR_INVALID_INPUT: i64 = 8;
const NET_ERR_INVALID_ADDR: i64 = 9;
const NET_ERR_CLOSED: i64 = 10;
const NET_ERR_WOULD_BLOCK: i64 = 11;
const NET_ERR_UNEXPECTED_EOF: i64 = 12;
const NET_ERR_UNSUPPORTED: i64 = 13;

fn io_err_to_net_code(err: &std::io::Error) -> i64 {
    use std::io::ErrorKind;
    match err.kind() {
        ErrorKind::ConnectionRefused => NET_ERR_CONNECTION_REFUSED,
        ErrorKind::ConnectionReset | ErrorKind::ConnectionAborted => NET_ERR_CONNECTION_RESET,
        ErrorKind::BrokenPipe => NET_ERR_BROKEN_PIPE,
        ErrorKind::AddrInUse => NET_ERR_ADDR_IN_USE,
        ErrorKind::AddrNotAvailable => NET_ERR_ADDR_NOT_AVAILABLE,
        ErrorKind::NotFound => NET_ERR_NOT_FOUND,
        ErrorKind::TimedOut => NET_ERR_TIMED_OUT,
        ErrorKind::PermissionDenied => NET_ERR_PERMISSION_DENIED,
        ErrorKind::InvalidInput => NET_ERR_INVALID_INPUT,
        ErrorKind::WouldBlock => NET_ERR_WOULD_BLOCK,
        ErrorKind::UnexpectedEof => NET_ERR_UNEXPECTED_EOF,
        ErrorKind::Unsupported => NET_ERR_UNSUPPORTED,
        _ => match err.raw_os_error() {
            Some(raw) if raw > 0 => -i64::from(raw),
            _ => NET_ERR_NOT_FOUND,
        },
    }
}

fn err_net(rt: &mut Runtime, code: i64) -> Value {
    let v = rt.gc.int_i64(code);
    rt.gc.alloc(Object::Tag1 {
        tag: crate::gc::TAG_ERR,
        payload: v,
    })
}

fn net_resolve_addrs(rt: &mut Runtime, host: &str, port: u16) -> Result<Vec<SocketAddr>, i64> {
    if let Ok(ip) = host.parse::<IpAddr>() {
        return Ok(vec![SocketAddr::new(ip, port)]);
    }
    let host_owned = host.to_owned();
    let Some(res) = crate::conc::run_blocking_rust(rt, move || {
        (host_owned.as_str(), port)
            .to_socket_addrs()
            .map(|iter| iter.collect::<Vec<_>>())
    }) else {
        return Err(NET_ERR_TIMED_OUT);
    };
    res.map_err(|e| io_err_to_net_code(&e))
}

pub(crate) fn net_dns_resolve(rt: &mut Runtime, host: Value) -> Value {
    let Ok(host_s) = read_str(rt, host) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let addrs = match net_resolve_addrs(rt, &host_s, 0) {
        Ok(list) => list,
        Err(code) => return err_net(rt, code),
    };
    let mut seen = Vec::new();
    for addr in addrs {
        let ip = addr.ip().to_string();
        if !seen.contains(&ip) {
            seen.push(ip);
        }
    }
    let mut items = Vec::with_capacity(seen.len());
    for ip in seen {
        let s = rt.gc.alloc(Object::Str(RtStr::new(ip)));
        rt.gc.pin(s);
        items.push(s);
    }
    let arr = rt.gc.alloc(Object::Array(items.clone()));
    for s in items {
        rt.gc.unpin(s);
    }
    ok(rt, arr)
}

pub(crate) fn net_tcp_connect(rt: &mut Runtime, host: Value, port: Value) -> Value {
    let Ok(host_s) = read_str(rt, host) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    let Ok(port_u) = read_u16(rt, port) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    #[cfg(unix)]
    if crate::conc::is_in_host_fiber(rt) {
        let addrs = match net_resolve_addrs(rt, &host_s, port_u) {
            Ok(list) => list,
            Err(code) => return err_net(rt, code),
        };
        let mut last_code = NET_ERR_INVALID_ADDR;
        for addr in addrs {
            match unix_sock_opts::connect_nonblocking(rt, addr) {
                Ok(stream) => {
                    let Ok(mut net) = rt.gc.shared.net.lock() else {
                        return err_net(rt, NET_ERR_CLOSED);
                    };
                    let id = net.insert_tcp_stream(stream);
                    drop(net);
                    let id_val = rt.gc.int_i64(id as i64);
                    return ok(rt, id_val);
                }
                Err(code) => {
                    if code == NET_ERR_TIMED_OUT && rt.unwinding != 0 {
                        return err_net(rt, NET_ERR_TIMED_OUT);
                    }
                    last_code = code;
                }
            }
        }
        return err_net(rt, last_code);
    }
    match TcpStream::connect((host_s.as_str(), port_u)) {
        Ok(stream) => {
            let Ok(mut net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            let id = net.insert_tcp_stream(stream);
            drop(net);
            let id_val = rt.gc.int_i64(id as i64);
            ok(rt, id_val)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_tcp_listen(rt: &mut Runtime, host: Value, port: Value) -> Value {
    let Ok(host_s) = read_str(rt, host) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    let Ok(port_u) = read_u16(rt, port) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    match TcpListener::bind((host_s.as_str(), port_u)) {
        Ok(listener) => {
            let Ok(mut net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            let id = net.alloc_id();
            net.tcp_listeners.insert(id, Arc::new(listener));
            drop(net);
            let id_val = rt.gc.int_i64(id as i64);
            ok(rt, id_val)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_tcp_accept(rt: &mut Runtime, listener_id: Value) -> Value {
    let Ok(lid) = read_u64(rt, listener_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let in_fiber = crate::conc::is_in_host_fiber(rt);
    let accepted = loop {
        let listener = {
            let Ok(net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            net.tcp_listeners.get(&lid).cloned()
        };
        let Some(listener) = listener else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        #[cfg(unix)]
        let raw_fd = {
            use std::os::fd::AsRawFd as _;
            if in_fiber {
                let _ = listener.set_nonblocking(true);
            }
            listener.as_raw_fd()
        };
        #[cfg(not(unix))]
        let raw_fd = -1i32;
        match listener.accept() {
            Err(ref e) if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 => {
                if crate::conc::yield_wait_fd(rt, raw_fd, 1) {
                    return err_net(rt, NET_ERR_TIMED_OUT);
                }
            }
            res => break res,
        }
    };
    match accepted {
        Ok((stream, peer)) => {
            let Ok(mut net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            let sid = net.insert_tcp_stream(stream);
            drop(net);
            let sid_v = rt.gc.int_i64(sid as i64);
            let host_v = rt.gc.alloc(Object::Str(RtStr::new(peer.ip().to_string())));
            rt.gc.pin(host_v);
            let port_v = rt.gc.int_i64(i64::from(peer.port()));
            let tup = rt.gc.alloc(Object::Tuple(vec![sid_v, host_v, port_v]));
            rt.gc.unpin(host_v);
            ok(rt, tup)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_tcp_read(rt: &mut Runtime, stream_id: Value, max_bytes: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let max_n = rt
        .gc
        .integer(max_bytes)
        .and_then(|n| n.to_usize())
        .unwrap_or(0)
        .min(NET_READ_CHUNK_CAP);
    if max_n == 0 {
        let empty = rt
            .gc
            .alloc(Object::Bytes(std::borrow::Cow::Owned(Vec::new())));
        return ok(rt, empty);
    }
    let in_fiber = crate::conc::is_in_host_fiber(rt);
    let res = loop {
        let stream = {
            let Ok(net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            net.get_tcp_reader(sid)
        };
        let Some(stream) = stream else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        #[cfg(unix)]
        let raw_fd = {
            use std::os::fd::AsRawFd as _;
            if in_fiber {
                let _ = stream.set_nonblocking(true);
            }
            stream.as_raw_fd()
        };
        #[cfg(not(unix))]
        let raw_fd = -1i32;
        let step = NET_READ_SCRATCH.with(|cell| {
            let mut scratch = cell.borrow_mut();
            if scratch.len() < max_n {
                scratch.resize(max_n, 0);
            }
            let Some(buf_slice) = scratch.get_mut(..max_n) else {
                return Ok(Vec::new());
            };
            (&*stream)
                .read(buf_slice)
                .map(|n| buf_slice.get(..n).unwrap_or(&[]).to_vec())
        });
        match step {
            Err(ref e) if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 => {
                if crate::conc::yield_wait_fd(rt, raw_fd, 1) {
                    return err_net(rt, NET_ERR_TIMED_OUT);
                }
            }
            res => break res,
        }
    };
    match res {
        Ok(data) => {
            let b = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(data)));
            ok(rt, b)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

#[allow(
    unsafe_code,
    reason = "reads directly into bounds-checked Sys::Buffer<U8> backing storage"
)]
pub(crate) fn net_tcp_read_buf(
    rt: &mut Runtime,
    stream_id: Value,
    buf_val: Value,
    offset: Value,
    count: Value,
) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some(off) = rt.gc.integer(offset).and_then(|n| n.to_usize()) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some(cnt) = rt.gc.integer(count).and_then(|n| n.to_usize()) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some((dst_ptr, dst_len)) = lang_rt_core::sys_buf_u8_ptr_len(buf_val.0, off, cnt) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    if dst_len == 0 {
        let zero = rt.gc.int_i64(0);
        return ok(rt, zero);
    }
    let in_fiber = crate::conc::is_in_host_fiber(rt);
    let res = loop {
        let stream = {
            let Ok(net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            net.get_tcp_reader(sid)
        };
        let Some(stream) = stream else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        #[cfg(unix)]
        let raw_fd = {
            use std::os::fd::AsRawFd as _;
            if in_fiber {
                let _ = stream.set_nonblocking(true);
            }
            stream.as_raw_fd()
        };
        #[cfg(not(unix))]
        let raw_fd = -1i32;
        // SAFETY: `dst_ptr..dst_ptr+dst_len` is a valid non-GC `Sys::Buffer<U8>` slice owned
        // exclusively by the caller for the entire duration of this call.
        let dst = unsafe { std::slice::from_raw_parts_mut(dst_ptr, dst_len) };
        match (&*stream).read(dst) {
            Err(ref e) if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 => {
                if crate::conc::yield_wait_fd(rt, raw_fd, 1) {
                    return err_net(rt, NET_ERR_TIMED_OUT);
                }
            }
            res => break res,
        }
    };
    match res {
        Ok(n) => {
            let v = rt.gc.int_i64(n as i64);
            ok(rt, v)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

fn net_tcp_write_bytes_slice(rt: &mut Runtime, sid: u64, slice: &[u8]) -> Value {
    if slice.is_empty() {
        let zero = rt.gc.int_i64(0);
        return ok(rt, zero);
    }
    let in_fiber = crate::conc::is_in_host_fiber(rt);
    let res = loop {
        let stream = {
            let Ok(net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            net.get_tcp_writer(sid)
        };
        let Some(stream) = stream else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        #[cfg(unix)]
        let raw_fd = {
            use std::os::fd::AsRawFd as _;
            if in_fiber {
                let _ = stream.set_nonblocking(true);
            }
            stream.as_raw_fd()
        };
        #[cfg(not(unix))]
        let raw_fd = -1i32;
        match (&*stream).write(slice) {
            Err(ref e) if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 => {
                if crate::conc::yield_wait_fd(rt, raw_fd, 4) {
                    return err_net(rt, NET_ERR_TIMED_OUT);
                }
            }
            res => break res,
        }
    };
    match res {
        Ok(n) => {
            let v = rt.gc.int_i64(n as i64);
            ok(rt, v)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_tcp_write(rt: &mut Runtime, stream_id: Value, data: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Ok(bytes) = read_bytes(rt, data) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    net_tcp_write_bytes_slice(rt, sid, &bytes)
}

pub(crate) fn net_tcp_write_slice(
    rt: &mut Runtime,
    stream_id: Value,
    data: Value,
    offset: Value,
    count: Value,
) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Ok(bytes) = read_bytes(rt, data) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some(off) = rt.gc.integer(offset).and_then(|n| n.to_usize()) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some(cnt) = rt.gc.integer(count).and_then(|n| n.to_usize()) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some(end) = off.checked_add(cnt) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some(sub) = bytes.get(off..end) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    net_tcp_write_bytes_slice(rt, sid, sub)
}

pub(crate) fn net_tcp_split(rt: &mut Runtime, stream_id: Value) -> Value {
    if let Ok(sid) = read_u64(rt, stream_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
        && let Some(entry) = net.tcp_streams.get_mut(&sid)
        && entry.state == TcpSplitState::Whole
    {
        entry.state = TcpSplitState::Split {
            reader_open: true,
            writer_open: true,
        };
    }
    Value::UNIT
}

pub(crate) fn net_tcp_reunite(rt: &mut Runtime, reader_id: Value, writer_id: Value) -> Value {
    let (Ok(rid), Ok(wid)) = (read_u64(rt, reader_id), read_u64(rt, writer_id)) else {
        return Value::boolean(false);
    };
    if rid != wid {
        return Value::boolean(false);
    }
    if let Ok(mut net) = rt.gc.shared.net.lock()
        && let Some(entry) = net.tcp_streams.get_mut(&rid)
        && entry.state
            == (TcpSplitState::Split {
                reader_open: true,
                writer_open: true,
            })
    {
        entry.state = TcpSplitState::Whole;
        return Value::boolean(true);
    }
    Value::boolean(false)
}

pub(crate) fn net_tcp_shutdown(rt: &mut Runtime, stream_id: Value, how_val: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let how = match how_val.small_int() {
        Some(0) => Shutdown::Read,
        Some(1) => Shutdown::Write,
        Some(2) => Shutdown::Both,
        _ => return err_net(rt, NET_ERR_INVALID_INPUT),
    };
    let stream = {
        let Ok(net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        match how {
            Shutdown::Read => net.get_tcp_reader(sid),
            Shutdown::Write => net.get_tcp_writer(sid),
            Shutdown::Both => net.get_tcp_stream(sid),
        }
    };
    let Some(stream) = stream else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    match stream.shutdown(how) {
        Ok(()) => ok(rt, Value::UNIT),
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_tcp_close(rt: &mut Runtime, stream_id: Value) -> Value {
    if let Ok(sid) = read_u64(rt, stream_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
    {
        let _ = net.tcp_streams.remove(&sid);
    }
    Value::UNIT
}

pub(crate) fn net_tcp_close_reader(rt: &mut Runtime, reader_id: Value) -> Value {
    if let Ok(rid) = read_u64(rt, reader_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
    {
        let remove = match net.tcp_streams.get_mut(&rid) {
            Some(entry) => match &mut entry.state {
                TcpSplitState::Whole => true,
                TcpSplitState::Split {
                    reader_open,
                    writer_open,
                } => {
                    *reader_open = false;
                    !*writer_open
                }
            },
            None => false,
        };
        if remove {
            let _ = net.tcp_streams.remove(&rid);
        }
    }
    Value::UNIT
}

pub(crate) fn net_tcp_close_writer(rt: &mut Runtime, writer_id: Value) -> Value {
    let mut to_shutdown = None;
    if let Ok(wid) = read_u64(rt, writer_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
    {
        let remove = match net.tcp_streams.get_mut(&wid) {
            Some(entry) => match &mut entry.state {
                TcpSplitState::Whole => true,
                TcpSplitState::Split {
                    reader_open,
                    writer_open,
                } => {
                    *writer_open = false;
                    if *reader_open {
                        to_shutdown = Some(Arc::clone(&entry.stream));
                        false
                    } else {
                        true
                    }
                }
            },
            None => false,
        };
        if remove {
            let _ = net.tcp_streams.remove(&wid);
        }
    }
    if let Some(stream) = to_shutdown {
        let _ = stream.shutdown(Shutdown::Write);
    }
    Value::UNIT
}

pub(crate) fn net_tcp_listener_close(rt: &mut Runtime, listener_id: Value) -> Value {
    if let Ok(lid) = read_u64(rt, listener_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
    {
        let _ = net.tcp_listeners.remove(&lid);
    }
    Value::UNIT
}

fn format_socket_addr_ok(rt: &mut Runtime, addr: SocketAddr) -> Value {
    let host_v = rt.gc.alloc(Object::Str(RtStr::new(addr.ip().to_string())));
    rt.gc.pin(host_v);
    let port_v = rt.gc.int_i64(i64::from(addr.port()));
    let tup = rt.gc.alloc(Object::Tuple(vec![host_v, port_v]));
    rt.gc.unpin(host_v);
    ok(rt, tup)
}

pub(crate) fn net_tcp_local_addr(rt: &mut Runtime, listener_id: Value) -> Value {
    let Ok(lid) = read_u64(rt, listener_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let listener = {
        let Ok(net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        net.tcp_listeners.get(&lid).cloned()
    };
    let Some(listener) = listener else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    match listener.local_addr() {
        Ok(addr) => format_socket_addr_ok(rt, addr),
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_tcp_stream_local_addr(rt: &mut Runtime, stream_id: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let stream = {
        let Ok(net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        net.get_tcp_stream(sid)
    };
    let Some(stream) = stream else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    match stream.local_addr() {
        Ok(addr) => format_socket_addr_ok(rt, addr),
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_tcp_stream_peer_addr(rt: &mut Runtime, stream_id: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let stream = {
        let Ok(net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        net.get_tcp_stream(sid)
    };
    let Some(stream) = stream else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    match stream.peer_addr() {
        Ok(addr) => format_socket_addr_ok(rt, addr),
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_udp_bind(rt: &mut Runtime, host: Value, port: Value) -> Value {
    let Ok(host_s) = read_str(rt, host) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    let Ok(port_u) = read_u16(rt, port) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    match UdpSocket::bind((host_s.as_str(), port_u)) {
        Ok(sock) => {
            let Ok(mut net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            let id = net.alloc_id();
            net.udp_sockets.insert(id, Arc::new(sock));
            drop(net);
            let id_val = rt.gc.int_i64(id as i64);
            ok(rt, id_val)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_udp_send_to(
    rt: &mut Runtime,
    sock_id: Value,
    data: Value,
    host: Value,
    port: Value,
) -> Value {
    let Ok(sid) = read_u64(rt, sock_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Ok(bytes) = read_bytes(rt, data) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Ok(host_s) = read_str(rt, host) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    let Ok(port_u) = read_u16(rt, port) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    let sock = {
        let Ok(net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        net.udp_sockets.get(&sid).cloned()
    };
    let Some(sock) = sock else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    match sock.send_to(&bytes, (host_s.as_str(), port_u)) {
        Ok(n) => {
            let v = rt.gc.int_i64(n as i64);
            ok(rt, v)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_udp_recv_from(rt: &mut Runtime, sock_id: Value, max_bytes: Value) -> Value {
    let Ok(sid) = read_u64(rt, sock_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let max_n = rt
        .gc
        .integer(max_bytes)
        .and_then(|n| n.to_usize())
        .unwrap_or(0)
        .min(65_536);
    let mut buf = vec![0u8; max_n];
    let in_fiber = crate::conc::is_in_host_fiber(rt);
    let res = loop {
        let sock = {
            let Ok(net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            net.udp_sockets.get(&sid).cloned()
        };
        let Some(sock) = sock else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        #[cfg(unix)]
        let raw_fd = {
            use std::os::fd::AsRawFd as _;
            if in_fiber {
                let _ = sock.set_nonblocking(true);
            }
            sock.as_raw_fd()
        };
        #[cfg(not(unix))]
        let raw_fd = -1i32;
        match sock.recv_from(&mut buf) {
            Err(ref e) if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 => {
                if crate::conc::yield_wait_fd(rt, raw_fd, 1) {
                    return err_net(rt, NET_ERR_TIMED_OUT);
                }
            }
            res => break res,
        }
    };
    match res {
        Ok((n, peer)) => {
            buf.truncate(n);
            let b_v = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(buf)));
            rt.gc.pin(b_v);
            let host_v = rt.gc.alloc(Object::Str(RtStr::new(peer.ip().to_string())));
            rt.gc.pin(host_v);
            let port_v = rt.gc.int_i64(i64::from(peer.port()));
            let tup = rt.gc.alloc(Object::Tuple(vec![b_v, host_v, port_v]));
            rt.gc.unpin(host_v);
            rt.gc.unpin(b_v);
            ok(rt, tup)
        }
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

pub(crate) fn net_udp_close(rt: &mut Runtime, sock_id: Value) -> Value {
    if let Ok(sid) = read_u64(rt, sock_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
    {
        let _ = net.udp_sockets.remove(&sid);
    }
    Value::UNIT
}

pub(crate) fn net_udp_local_addr(rt: &mut Runtime, sock_id: Value) -> Value {
    let Ok(sid) = read_u64(rt, sock_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let sock = {
        let Ok(net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        net.udp_sockets.get(&sid).cloned()
    };
    let Some(sock) = sock else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    match sock.local_addr() {
        Ok(addr) => format_socket_addr_ok(rt, addr),
        Err(e) => err_net(rt, io_err_to_net_code(&e)),
    }
}

#[cfg(unix)]
#[allow(
    unsafe_code,
    reason = "POSIX setsockopt/socket/bind/listen for Net TCP options"
)]
mod unix_sock_opts {
    use std::net::{SocketAddr, TcpListener, TcpStream};
    use std::os::fd::FromRawFd as _;

    #[cfg(target_os = "macos")]
    const SOL_SOCKET: i32 = 0xffff;
    #[cfg(not(target_os = "macos"))]
    const SOL_SOCKET: i32 = 1;

    #[cfg(target_os = "macos")]
    const SO_REUSEADDR: i32 = 0x0004;
    #[cfg(not(target_os = "macos"))]
    const SO_REUSEADDR: i32 = 2;

    #[cfg(target_os = "macos")]
    const SO_ERROR: i32 = 0x1007;
    #[cfg(not(target_os = "macos"))]
    const SO_ERROR: i32 = 4;

    #[cfg(target_os = "macos")]
    const SO_SNDBUF: i32 = 0x1001;
    #[cfg(not(target_os = "macos"))]
    const SO_SNDBUF: i32 = 7;

    #[cfg(target_os = "macos")]
    const SO_RCVBUF: i32 = 0x1002;
    #[cfg(not(target_os = "macos"))]
    const SO_RCVBUF: i32 = 8;

    #[cfg(target_os = "macos")]
    const SO_KEEPALIVE: i32 = 0x0008;
    #[cfg(not(target_os = "macos"))]
    const SO_KEEPALIVE: i32 = 9;

    const IPPROTO_TCP: i32 = 6;
    #[cfg(target_os = "macos")]
    const TCP_KEEPIDLE: i32 = 0x10;
    #[cfg(not(target_os = "macos"))]
    const TCP_KEEPIDLE: i32 = 4;

    const F_GETFD: i32 = 1;
    const F_SETFD: i32 = 2;
    const F_GETFL: i32 = 3;
    const F_SETFL: i32 = 4;
    const FD_CLOEXEC: i32 = 1;
    #[cfg(target_os = "macos")]
    const O_NONBLOCK: i32 = 0x0004;
    #[cfg(not(target_os = "macos"))]
    const O_NONBLOCK: i32 = 0x0800;

    #[cfg(target_os = "macos")]
    const EINPROGRESS: i32 = 36;
    #[cfg(not(target_os = "macos"))]
    const EINPROGRESS: i32 = 115;

    const AF_INET: i32 = 2;
    #[cfg(target_os = "macos")]
    const AF_INET6: i32 = 30;
    #[cfg(not(target_os = "macos"))]
    const AF_INET6: i32 = 10;
    const SOCK_STREAM: i32 = 1;

    #[repr(C)]
    struct SockAddrIn {
        #[cfg(target_os = "macos")]
        sin_len: u8,
        #[cfg(target_os = "macos")]
        sin_family: u8,
        #[cfg(not(target_os = "macos"))]
        sin_family: u16,
        sin_port: u16,
        sin_addr: [u8; 4],
        sin_zero: [u8; 8],
    }

    #[repr(C)]
    struct SockAddrIn6 {
        #[cfg(target_os = "macos")]
        sin6_len: u8,
        #[cfg(target_os = "macos")]
        sin6_family: u8,
        #[cfg(not(target_os = "macos"))]
        sin6_family: u16,
        sin6_port: u16,
        sin6_flowinfo: u32,
        sin6_addr: [u8; 16],
        sin6_scope_id: u32,
    }

    unsafe extern "C" {
        fn socket(domain: i32, ty: i32, protocol: i32) -> i32;
        fn setsockopt(
            fd: i32,
            level: i32,
            optname: i32,
            optval: *const std::ffi::c_void,
            optlen: u32,
        ) -> i32;
        fn getsockopt(
            fd: i32,
            level: i32,
            optname: i32,
            optval: *mut std::ffi::c_void,
            optlen: *mut u32,
        ) -> i32;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn bind(fd: i32, addr: *const std::ffi::c_void, addrlen: u32) -> i32;
        fn connect(fd: i32, addr: *const std::ffi::c_void, addrlen: u32) -> i32;
        fn listen(fd: i32, backlog: i32) -> i32;
        fn close(fd: i32) -> i32;
    }

    pub(super) fn set_buf_and_keepalive(
        fd: i32,
        send_buf: i64,
        recv_buf: i64,
        keep_alive_ms: i64,
    ) -> std::io::Result<()> {
        if send_buf >= 0 {
            let v = i32::try_from(send_buf).unwrap_or(i32::MAX);
            // SAFETY: valid `int` option value for `SO_SNDBUF`.
            let rc = unsafe {
                setsockopt(
                    fd,
                    SOL_SOCKET,
                    SO_SNDBUF,
                    (&raw const v).cast(),
                    std::mem::size_of::<i32>() as u32,
                )
            };
            if rc < 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
        if recv_buf >= 0 {
            let v = i32::try_from(recv_buf).unwrap_or(i32::MAX);
            // SAFETY: valid `int` option value for `SO_RCVBUF`.
            let rc = unsafe {
                setsockopt(
                    fd,
                    SOL_SOCKET,
                    SO_RCVBUF,
                    (&raw const v).cast(),
                    std::mem::size_of::<i32>() as u32,
                )
            };
            if rc < 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
        if keep_alive_ms >= 0 {
            let enable: i32 = i32::from(keep_alive_ms > 0);
            // SAFETY: valid `int` option value for `SO_KEEPALIVE`.
            let rc = unsafe {
                setsockopt(
                    fd,
                    SOL_SOCKET,
                    SO_KEEPALIVE,
                    (&raw const enable).cast(),
                    std::mem::size_of::<i32>() as u32,
                )
            };
            if rc < 0 {
                return Err(std::io::Error::last_os_error());
            }
            if keep_alive_ms > 0 {
                let secs = i32::try_from(keep_alive_ms.saturating_add(999) / 1000)
                    .unwrap_or(i32::MAX)
                    .max(1);
                // SAFETY: valid `int` seconds value for `TCP_KEEPIDLE` / `TCP_KEEPALIVE`.
                let _ = unsafe {
                    setsockopt(
                        fd,
                        IPPROTO_TCP,
                        TCP_KEEPIDLE,
                        (&raw const secs).cast(),
                        std::mem::size_of::<i32>() as u32,
                    )
                };
            }
        }
        Ok(())
    }

    pub(super) fn connect_nonblocking(
        rt: &mut crate::Runtime,
        addr: SocketAddr,
    ) -> Result<TcpStream, i64> {
        let domain = match addr {
            SocketAddr::V4(_) => AF_INET,
            SocketAddr::V6(_) => AF_INET6,
        };
        // SAFETY: create TCP socket.
        let fd = unsafe { socket(domain, SOCK_STREAM, 0) };
        if fd < 0 {
            return Err(super::io_err_to_net_code(&std::io::Error::last_os_error()));
        }
        // SAFETY: configure `FD_CLOEXEC` and `O_NONBLOCK` on newly created socket `fd`.
        unsafe {
            let fd_fl = fcntl(fd, F_GETFD);
            if fd_fl >= 0 {
                let _ = fcntl(fd, F_SETFD, fd_fl | FD_CLOEXEC);
            }
            let fl = fcntl(fd, F_GETFL);
            if fl >= 0 {
                let _ = fcntl(fd, F_SETFL, fl | O_NONBLOCK);
            }
        }
        let conn_rc = match addr {
            SocketAddr::V4(v4) => {
                let sa = SockAddrIn {
                    #[cfg(target_os = "macos")]
                    sin_len: std::mem::size_of::<SockAddrIn>() as u8,
                    #[cfg(target_os = "macos")]
                    sin_family: AF_INET as u8,
                    #[cfg(not(target_os = "macos"))]
                    sin_family: AF_INET as u16,
                    sin_port: v4.port().to_be(),
                    sin_addr: v4.ip().octets(),
                    sin_zero: [0; 8],
                };
                // SAFETY: `sa` is a valid IPv4 `sockaddr_in`.
                unsafe {
                    connect(
                        fd,
                        (&raw const sa).cast(),
                        std::mem::size_of::<SockAddrIn>() as u32,
                    )
                }
            }
            SocketAddr::V6(v6) => {
                let sa = SockAddrIn6 {
                    #[cfg(target_os = "macos")]
                    sin6_len: std::mem::size_of::<SockAddrIn6>() as u8,
                    #[cfg(target_os = "macos")]
                    sin6_family: AF_INET6 as u8,
                    #[cfg(not(target_os = "macos"))]
                    sin6_family: AF_INET6 as u16,
                    sin6_port: v6.port().to_be(),
                    sin6_flowinfo: v6.flowinfo(),
                    sin6_addr: v6.ip().octets(),
                    sin6_scope_id: v6.scope_id(),
                };
                // SAFETY: `sa` is a valid IPv6 `sockaddr_in6`.
                unsafe {
                    connect(
                        fd,
                        (&raw const sa).cast(),
                        std::mem::size_of::<SockAddrIn6>() as u32,
                    )
                }
            }
        };
        if conn_rc < 0 {
            let err = std::io::Error::last_os_error();
            if err.raw_os_error() == Some(EINPROGRESS)
                || err.kind() == std::io::ErrorKind::WouldBlock
            {
                if crate::conc::yield_wait_fd(rt, fd, 4) {
                    // SAFETY: close connecting socket on fiber cancellation.
                    unsafe {
                        let _ = close(fd);
                    }
                    return Err(super::NET_ERR_TIMED_OUT);
                }
                let mut so_err: i32 = 0;
                let mut opt_len = std::mem::size_of::<i32>() as u32;
                // SAFETY: query `SO_ERROR` after non-blocking `connect` readiness.
                let grc = unsafe {
                    getsockopt(
                        fd,
                        SOL_SOCKET,
                        SO_ERROR,
                        (&raw mut so_err).cast(),
                        &raw mut opt_len,
                    )
                };
                if grc < 0 {
                    let gerr = std::io::Error::last_os_error();
                    // SAFETY: close socket on getsockopt error.
                    unsafe {
                        let _ = close(fd);
                    }
                    return Err(super::io_err_to_net_code(&gerr));
                }
                if so_err != 0 {
                    // SAFETY: close socket on failed async connect.
                    unsafe {
                        let _ = close(fd);
                    }
                    return Err(super::io_err_to_net_code(
                        &std::io::Error::from_raw_os_error(so_err),
                    ));
                }
            } else {
                // SAFETY: close socket on immediate connect failure.
                unsafe {
                    let _ = close(fd);
                }
                return Err(super::io_err_to_net_code(&err));
            }
        }
        // SAFETY: `fd` is a valid connected TCP socket uniquely owned here.
        Ok(unsafe { TcpStream::from_raw_fd(fd) })
    }

    pub(super) fn listen_with_reuse(
        addr: SocketAddr,
        reuse_addr: bool,
    ) -> std::io::Result<TcpListener> {
        let domain = match addr {
            SocketAddr::V4(_) => AF_INET,
            SocketAddr::V6(_) => AF_INET6,
        };
        // SAFETY: create TCP socket.
        let fd = unsafe { socket(domain, SOCK_STREAM, 0) };
        if fd < 0 {
            return Err(std::io::Error::last_os_error());
        }
        let opt: i32 = i32::from(reuse_addr);
        // SAFETY: set `SO_REUSEADDR` prior to `bind(2)`.
        if unsafe {
            setsockopt(
                fd,
                SOL_SOCKET,
                SO_REUSEADDR,
                (&raw const opt).cast(),
                std::mem::size_of::<i32>() as u32,
            )
        } < 0
        {
            let err = std::io::Error::last_os_error();
            // SAFETY: cleanup fd on error.
            unsafe {
                let _ = close(fd);
            }
            return Err(err);
        }
        let bind_rc = match addr {
            SocketAddr::V4(v4) => {
                let sa = SockAddrIn {
                    #[cfg(target_os = "macos")]
                    sin_len: std::mem::size_of::<SockAddrIn>() as u8,
                    #[cfg(target_os = "macos")]
                    sin_family: AF_INET as u8,
                    #[cfg(not(target_os = "macos"))]
                    sin_family: AF_INET as u16,
                    sin_port: v4.port().to_be(),
                    sin_addr: v4.ip().octets(),
                    sin_zero: [0; 8],
                };
                // SAFETY: `sa` is a valid IPv4 `sockaddr_in`.
                unsafe {
                    bind(
                        fd,
                        (&raw const sa).cast(),
                        std::mem::size_of::<SockAddrIn>() as u32,
                    )
                }
            }
            SocketAddr::V6(v6) => {
                let sa = SockAddrIn6 {
                    #[cfg(target_os = "macos")]
                    sin6_len: std::mem::size_of::<SockAddrIn6>() as u8,
                    #[cfg(target_os = "macos")]
                    sin6_family: AF_INET6 as u8,
                    #[cfg(not(target_os = "macos"))]
                    sin6_family: AF_INET6 as u16,
                    sin6_port: v6.port().to_be(),
                    sin6_flowinfo: v6.flowinfo(),
                    sin6_addr: v6.ip().octets(),
                    sin6_scope_id: v6.scope_id(),
                };
                // SAFETY: `sa` is a valid IPv6 `sockaddr_in6`.
                unsafe {
                    bind(
                        fd,
                        (&raw const sa).cast(),
                        std::mem::size_of::<SockAddrIn6>() as u32,
                    )
                }
            }
        };
        if bind_rc < 0 {
            let err = std::io::Error::last_os_error();
            // SAFETY: cleanup fd on error.
            unsafe {
                let _ = close(fd);
            }
            return Err(err);
        }
        // SAFETY: listen on bound socket fd.
        if unsafe { listen(fd, 128) } < 0 {
            let err = std::io::Error::last_os_error();
            // SAFETY: cleanup fd on error.
            unsafe {
                let _ = close(fd);
            }
            return Err(err);
        }
        // SAFETY: `fd` is a valid bound and listening TCP socket uniquely owned here.
        Ok(unsafe { TcpListener::from_raw_fd(fd) })
    }
}

pub(crate) fn net_tcp_listen_opts(
    rt: &mut Runtime,
    host: Value,
    port: Value,
    reuse_addr: Value,
) -> Value {
    let Ok(host_s) = read_str(rt, host) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    let Ok(port_u) = read_u16(rt, port) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    let Some(reuse) = reuse_addr.as_bool() else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    #[cfg(unix)]
    {
        let addrs: Vec<_> = match (host_s.as_str(), port_u).to_socket_addrs() {
            Ok(iter) => iter.collect(),
            Err(e) => return err_net(rt, io_err_to_net_code(&e)),
        };
        let mut last_err = None;
        for addr in addrs {
            match unix_sock_opts::listen_with_reuse(addr, reuse) {
                Ok(listener) => {
                    let Ok(mut net) = rt.gc.shared.net.lock() else {
                        return err_net(rt, NET_ERR_CLOSED);
                    };
                    let id = net.alloc_id();
                    net.tcp_listeners.insert(id, Arc::new(listener));
                    drop(net);
                    let id_val = rt.gc.int_i64(id as i64);
                    return ok(rt, id_val);
                }
                Err(e) => last_err = Some(e),
            }
        }
        match last_err {
            Some(e) => err_net(rt, io_err_to_net_code(&e)),
            None => err_net(rt, NET_ERR_INVALID_ADDR),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = reuse;
        net_tcp_listen(rt, host, port)
    }
}

pub(crate) fn net_tcp_set_options(
    rt: &mut Runtime,
    stream_id: Value,
    nodelay: Value,
    send_buf: Value,
    recv_buf: Value,
    keep_alive_ms: Value,
) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Some(nd) = nodelay.as_bool() else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let sbuf = rt
        .gc
        .integer(send_buf)
        .and_then(|n| n.to_i64())
        .unwrap_or(-1);
    let rbuf = rt
        .gc
        .integer(recv_buf)
        .and_then(|n| n.to_i64())
        .unwrap_or(-1);
    let ka_ms = rt
        .gc
        .integer(keep_alive_ms)
        .and_then(|n| n.to_i64())
        .unwrap_or(-1);
    let stream = {
        let Ok(net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        net.get_tcp_stream(sid)
    };
    let Some(stream) = stream else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    if let Err(e) = stream.set_nodelay(nd) {
        return err_net(rt, io_err_to_net_code(&e));
    }
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd as _;
        if let Err(e) = unix_sock_opts::set_buf_and_keepalive(stream.as_raw_fd(), sbuf, rbuf, ka_ms)
        {
            return err_net(rt, io_err_to_net_code(&e));
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (sbuf, rbuf, ka_ms);
    }
    ok(rt, Value::UNIT)
}

pub(crate) fn net_tcp_into_fd(rt: &mut Runtime, stream_id: Value, nonblocking: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    if (sid & HOST_NET_ID_BIT) == 0 {
        return err_net(rt, NET_ERR_UNSUPPORTED);
    }
    let Some(nb) = nonblocking.as_bool() else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let entry = {
        let Ok(mut net) = rt.gc.shared.net.lock() else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        match net.tcp_streams.get(&sid) {
            Some(e) if e.state == TcpSplitState::Whole => net.tcp_streams.remove(&sid),
            _ => None,
        }
    };
    let Some(entry) = entry else {
        return err_net(rt, NET_ERR_CLOSED);
    };
    let stream = match Arc::try_unwrap(entry.stream) {
        Ok(s) => s,
        Err(arc) => match arc.try_clone() {
            Ok(s) => s,
            Err(e) => return err_net(rt, io_err_to_net_code(&e)),
        },
    };
    #[cfg(unix)]
    {
        use std::os::fd::IntoRawFd as _;
        if let Err(e) = stream.set_nonblocking(nb) {
            return err_net(rt, io_err_to_net_code(&e));
        }
        let raw_fd = stream.into_raw_fd();
        let fd_v = rt.gc.int_i64(i64::from(raw_fd));
        ok(rt, fd_v)
    }
    #[cfg(not(unix))]
    {
        let _ = (stream, nb);
        err_net(rt, NET_ERR_UNSUPPORTED)
    }
}

pub(crate) fn net_unix_connect(rt: &mut Runtime, path: Value) -> Value {
    let Ok(path_s) = read_str(rt, path) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    #[cfg(unix)]
    {
        match std::os::unix::net::UnixStream::connect(&path_s) {
            Ok(stream) => {
                let Ok(mut net) = rt.gc.shared.net.lock() else {
                    return err_net(rt, NET_ERR_CLOSED);
                };
                let id = net.alloc_id();
                net.unix_streams.insert(id, Arc::new(stream));
                drop(net);
                let id_val = rt.gc.int_i64(id as i64);
                ok(rt, id_val)
            }
            Err(e) => err_net(rt, io_err_to_net_code(&e)),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = path_s;
        err_net(rt, NET_ERR_UNSUPPORTED)
    }
}

pub(crate) fn net_unix_listen(rt: &mut Runtime, path: Value) -> Value {
    let Ok(path_s) = read_str(rt, path) else {
        return err_net(rt, NET_ERR_INVALID_ADDR);
    };
    #[cfg(unix)]
    {
        match std::os::unix::net::UnixListener::bind(&path_s) {
            Ok(listener) => {
                let Ok(mut net) = rt.gc.shared.net.lock() else {
                    return err_net(rt, NET_ERR_CLOSED);
                };
                let id = net.alloc_id();
                net.unix_listeners.insert(id, Arc::new(listener));
                drop(net);
                let id_val = rt.gc.int_i64(id as i64);
                ok(rt, id_val)
            }
            Err(e) => err_net(rt, io_err_to_net_code(&e)),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = path_s;
        err_net(rt, NET_ERR_UNSUPPORTED)
    }
}

pub(crate) fn net_unix_accept(rt: &mut Runtime, listener_id: Value) -> Value {
    let Ok(lid) = read_u64(rt, listener_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd as _;
        let in_fiber = crate::conc::is_in_host_fiber(rt);
        let accepted = loop {
            let listener = {
                let Ok(net) = rt.gc.shared.net.lock() else {
                    return err_net(rt, NET_ERR_CLOSED);
                };
                net.unix_listeners.get(&lid).cloned()
            };
            let Some(listener) = listener else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            if in_fiber {
                let _ = listener.set_nonblocking(true);
            }
            let raw_fd = listener.as_raw_fd();
            match listener.accept() {
                Err(ref e)
                    if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 =>
                {
                    if crate::conc::yield_wait_fd(rt, raw_fd, 1) {
                        return err_net(rt, NET_ERR_TIMED_OUT);
                    }
                }
                res => break res,
            }
        };
        match accepted {
            Ok((stream, _addr)) => {
                let Ok(mut net) = rt.gc.shared.net.lock() else {
                    return err_net(rt, NET_ERR_CLOSED);
                };
                let sid = net.alloc_id();
                net.unix_streams.insert(sid, Arc::new(stream));
                drop(net);
                let sid_v = rt.gc.int_i64(sid as i64);
                ok(rt, sid_v)
            }
            Err(e) => err_net(rt, io_err_to_net_code(&e)),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = lid;
        err_net(rt, NET_ERR_UNSUPPORTED)
    }
}

pub(crate) fn net_unix_read(rt: &mut Runtime, stream_id: Value, max_bytes: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd as _;
        let max_n = rt
            .gc
            .integer(max_bytes)
            .and_then(|n| n.to_usize())
            .unwrap_or(0)
            .min(NET_READ_CHUNK_CAP);
        if max_n == 0 {
            let empty = rt
                .gc
                .alloc(Object::Bytes(std::borrow::Cow::Owned(Vec::new())));
            return ok(rt, empty);
        }
        let in_fiber = crate::conc::is_in_host_fiber(rt);
        let res = loop {
            let stream = {
                let Ok(net) = rt.gc.shared.net.lock() else {
                    return err_net(rt, NET_ERR_CLOSED);
                };
                net.unix_streams.get(&sid).cloned()
            };
            let Some(stream) = stream else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            if in_fiber {
                let _ = stream.set_nonblocking(true);
            }
            let raw_fd = stream.as_raw_fd();
            let step = NET_READ_SCRATCH.with(|cell| {
                let mut scratch = cell.borrow_mut();
                if scratch.len() < max_n {
                    scratch.resize(max_n, 0);
                }
                let Some(buf_slice) = scratch.get_mut(..max_n) else {
                    return Ok(Vec::new());
                };
                (&*stream)
                    .read(buf_slice)
                    .map(|n| buf_slice.get(..n).unwrap_or(&[]).to_vec())
            });
            match step {
                Err(ref e)
                    if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 =>
                {
                    if crate::conc::yield_wait_fd(rt, raw_fd, 1) {
                        return err_net(rt, NET_ERR_TIMED_OUT);
                    }
                }
                res => break res,
            }
        };
        match res {
            Ok(data) => {
                let b = rt.gc.alloc(Object::Bytes(std::borrow::Cow::Owned(data)));
                ok(rt, b)
            }
            Err(e) => err_net(rt, io_err_to_net_code(&e)),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (sid, max_bytes);
        err_net(rt, NET_ERR_UNSUPPORTED)
    }
}

pub(crate) fn net_unix_write(rt: &mut Runtime, stream_id: Value, data: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    let Ok(bytes) = read_bytes(rt, data) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd as _;
        let in_fiber = crate::conc::is_in_host_fiber(rt);
        let res = loop {
            let stream = {
                let Ok(net) = rt.gc.shared.net.lock() else {
                    return err_net(rt, NET_ERR_CLOSED);
                };
                net.unix_streams.get(&sid).cloned()
            };
            let Some(stream) = stream else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            if in_fiber {
                let _ = stream.set_nonblocking(true);
            }
            let raw_fd = stream.as_raw_fd();
            match (&*stream).write(&bytes) {
                Err(ref e)
                    if in_fiber && e.kind() == std::io::ErrorKind::WouldBlock && raw_fd >= 0 =>
                {
                    if crate::conc::yield_wait_fd(rt, raw_fd, 4) {
                        return err_net(rt, NET_ERR_TIMED_OUT);
                    }
                }
                res => break res,
            }
        };
        match res {
            Ok(n) => {
                let v = rt.gc.int_i64(n as i64);
                ok(rt, v)
            }
            Err(e) => err_net(rt, io_err_to_net_code(&e)),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (sid, bytes);
        err_net(rt, NET_ERR_UNSUPPORTED)
    }
}

pub(crate) fn net_unix_close(rt: &mut Runtime, stream_id: Value) -> Value {
    #[cfg(unix)]
    if let Ok(sid) = read_u64(rt, stream_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
    {
        let _ = net.unix_streams.remove(&sid);
    }
    #[cfg(not(unix))]
    let _ = (rt, stream_id);
    Value::UNIT
}

pub(crate) fn net_unix_listener_close(rt: &mut Runtime, listener_id: Value) -> Value {
    #[cfg(unix)]
    if let Ok(lid) = read_u64(rt, listener_id)
        && let Ok(mut net) = rt.gc.shared.net.lock()
    {
        let _ = net.unix_listeners.remove(&lid);
    }
    #[cfg(not(unix))]
    let _ = (rt, listener_id);
    Value::UNIT
}

pub(crate) fn net_unix_into_fd(rt: &mut Runtime, stream_id: Value, nonblocking: Value) -> Value {
    let Ok(sid) = read_u64(rt, stream_id) else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    if (sid & HOST_NET_ID_BIT) == 0 {
        return err_net(rt, NET_ERR_UNSUPPORTED);
    }
    let Some(nb) = nonblocking.as_bool() else {
        return err_net(rt, NET_ERR_INVALID_INPUT);
    };
    #[cfg(unix)]
    {
        use std::os::fd::IntoRawFd as _;
        let stream = {
            let Ok(mut net) = rt.gc.shared.net.lock() else {
                return err_net(rt, NET_ERR_CLOSED);
            };
            net.unix_streams.remove(&sid)
        };
        let Some(arc) = stream else {
            return err_net(rt, NET_ERR_CLOSED);
        };
        let stream = match Arc::try_unwrap(arc) {
            Ok(s) => s,
            Err(arc) => match arc.try_clone() {
                Ok(s) => s,
                Err(e) => return err_net(rt, io_err_to_net_code(&e)),
            },
        };
        if let Err(e) = stream.set_nonblocking(nb) {
            return err_net(rt, io_err_to_net_code(&e));
        }
        let raw_fd = stream.into_raw_fd();
        let fd_v = rt.gc.int_i64(i64::from(raw_fd));
        ok(rt, fd_v)
    }
    #[cfg(not(unix))]
    {
        let _ = nb;
        err_net(rt, NET_ERR_UNSUPPORTED)
    }
}
