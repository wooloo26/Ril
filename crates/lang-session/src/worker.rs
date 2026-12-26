use std::{
    fmt,
    io::{self, Read},
    process::{Command, Stdio},
    sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use crate::ExecOutput;

#[derive(Debug)]
pub struct WorkerError(String);

impl fmt::Display for WorkerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for WorkerError {}

const OUTPUT_LIMIT: usize = 1024 * 1024;
const WORKER_TIMEOUT: Duration = Duration::from_secs(5);

pub fn run_worker(command: &mut Command) -> Result<ExecOutput, WorkerError> {
    let wrap = |err: io::Error| WorkerError(err.to_string());
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(wrap)?;
    let total = Arc::new(AtomicUsize::new(0));
    let stdout = read_pipe(
        child
            .stdout
            .take()
            .ok_or_else(|| WorkerError("worker stdout unavailable".into()))?,
        Arc::clone(&total),
    );
    let stderr = read_pipe(
        child
            .stderr
            .take()
            .ok_or_else(|| WorkerError("worker stderr unavailable".into()))?,
        Arc::clone(&total),
    );
    let start = Instant::now();
    let mut status = None;
    loop {
        if total.load(Ordering::Relaxed) > OUTPUT_LIMIT || start.elapsed() >= WORKER_TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            return Err(WorkerError(
                if total.load(Ordering::Relaxed) > OUTPUT_LIMIT {
                    "worker exceeded 1 MiB output limit".into()
                } else {
                    "worker exceeded 5s timeout".into()
                },
            ));
        }
        if status.is_none() {
            status = child.try_wait().map_err(wrap)?;
        }
        if let Some(status) = status
            && stdout.is_finished()
            && stderr.is_finished()
        {
            let collect = |reader: thread::JoinHandle<io::Result<Vec<u8>>>| {
                reader
                    .join()
                    .map_err(|_| WorkerError("worker output reader panicked".into()))?
                    .map_err(wrap)
            };
            return Ok(ExecOutput {
                stdout: collect(stdout)?,
                stderr: collect(stderr)?,
                status,
            });
        }
        thread::sleep(Duration::from_millis(5));
    }
}

fn read_pipe(
    mut pipe: impl Read + Send + 'static,
    total: Arc<AtomicUsize>,
) -> thread::JoinHandle<io::Result<Vec<u8>>> {
    thread::spawn(move || {
        let mut result = Vec::new();
        let mut buffer = [0; 8192];
        loop {
            let count = pipe.read(&mut buffer)?;
            if count == 0 || total.fetch_add(count, Ordering::Relaxed) + count > OUTPUT_LIMIT {
                return Ok(result);
            }
            if let Some(bytes) = buffer.get(..count) {
                result.extend_from_slice(bytes);
            }
        }
    })
}
