use lang_abi::ctl::{
    UNWIND_ABORT, UNWIND_CTL_ABORT, UNWIND_EXIT, UNWIND_NONE, UNWIND_OOM, UNWIND_PANIC,
};
use lang_abi::layout;

use crate::{
    GcRuntime, ObjRef, Value,
    gc::{
        GcArray, GcClosure, GcF64, GcFloatArray, GcHeader, GcRecordHeader, GcSeqHeader, GcTag1,
        GcTag2, RootFrameHeader,
    },
};

#[derive(Default)]
pub(crate) enum UnwindState {
    #[default]
    None,
    Panic(String),
    #[cfg_attr(miri, allow(dead_code))]
    Abort,
    #[cfg_attr(miri, allow(dead_code))]
    CtlAbort {
        prompt_id: u64,
        op: u64,
        args: Value,
    },
    Exit(i32),
    Oom,
}

#[derive(Default)]
#[repr(C)]
pub struct Runtime {
    pub unwinding: u8,
    pub gc: GcRuntime,
    unwind_state: UnwindState,
    suspended: Vec<UnwindState>,
    pub(crate) ctl: crate::ctl::State,
    pub(crate) conc: crate::conc::ConcState,
    clock_origin: Option<std::time::Instant>,
    pub(crate) procs: crate::sys::ProcTable,
    pub(crate) net: crate::sys::NetTable,
    pub(crate) stdout_capture: Option<Vec<u8>>,
    pub(crate) stderr_capture: Option<Vec<u8>>,
    pub(crate) argv_override: Option<Vec<String>>,
}

const _: () = {
    assert!(std::mem::offset_of!(Runtime, unwinding) == layout::RT_UNWINDING_OFF);
    assert!(std::mem::offset_of!(Runtime, gc) == layout::RT_GC_OFF);
    assert!(std::mem::offset_of!(GcRuntime, top_frame) == layout::GC_TOP_FRAME_OFF);
    assert!(std::mem::offset_of!(GcRuntime, has_drafts) == layout::GC_HAS_DRAFTS_OFF);
    assert!(
        std::mem::offset_of!(Runtime, gc) + std::mem::offset_of!(GcRuntime, top_frame)
            == layout::RT_TOP_FRAME_OFF
    );
    assert!(
        std::mem::offset_of!(Runtime, gc) + std::mem::offset_of!(GcRuntime, has_drafts)
            == layout::RT_HAS_DRAFTS_OFF
    );
    assert!(std::mem::offset_of!(GcRuntime, active_arena) == layout::GC_ACTIVE_ARENA_OFF);
    assert!(
        std::mem::offset_of!(Runtime, gc) + std::mem::offset_of!(GcRuntime, active_arena)
            == layout::RT_ACTIVE_ARENA_OFF
    );
    assert!(std::mem::offset_of!(RootFrameHeader, prev) == layout::ROOT_FRAME_PREV_OFF);
    assert!(std::mem::offset_of!(RootFrameHeader, count) == layout::ROOT_FRAME_COUNT_OFF);
    assert!(std::mem::size_of::<RootFrameHeader>() == layout::ROOT_FRAME_HEADER_SIZE);
    assert!(std::mem::offset_of!(GcHeader, next) == layout::HDR_NEXT_OFF);
    assert!(std::mem::offset_of!(GcHeader, kind) == layout::HDR_KIND_OFF);
    assert!(std::mem::offset_of!(GcHeader, flags) == layout::HDR_FLAGS_OFF);
    assert!(std::mem::offset_of!(GcHeader, age) == layout::HDR_AGE_OFF);
    assert!(std::mem::offset_of!(GcHeader, aux) == layout::HDR_AUX_OFF);
    assert!(std::mem::size_of::<GcHeader>() == layout::HDR_SIZE);
    assert!(std::mem::offset_of!(GcTag1, payload) == layout::TAG_PAYLOAD_OFF);
    assert!(std::mem::offset_of!(GcTag2, a) == layout::TAG2_A_OFF);
    assert!(std::mem::offset_of!(GcTag2, b) == layout::TAG2_B_OFF);
    assert!(std::mem::offset_of!(GcF64, bits) == layout::F64_BITS_OFF);
    assert!(std::mem::offset_of!(GcClosure, function) == layout::CLOSURE_FN_OFF);
    assert!(std::mem::offset_of!(GcClosure, arity) == layout::CLOSURE_ARITY_OFF);
    assert!(std::mem::offset_of!(GcClosure, environment) == layout::CLOSURE_ENV_OFF);
    assert!(std::mem::offset_of!(GcRecordHeader, len) == layout::REC_LEN_OFF);
    assert!(std::mem::size_of::<GcRecordHeader>() == layout::REC_FIELDS_OFF);
    assert!(std::mem::offset_of!(GcSeqHeader, len) == layout::SEQ_LEN_OFF);
    assert!(std::mem::size_of::<GcSeqHeader>() == layout::SEQ_ITEMS_OFF);
    assert!(std::mem::offset_of!(GcArray, ptr) == layout::ARR_PTR_OFF);
    assert!(std::mem::offset_of!(GcArray, len) == layout::ARR_LEN_OFF);
    assert!(std::mem::offset_of!(GcArray, cap) == layout::ARR_CAP_OFF);
    assert!(std::mem::offset_of!(GcFloatArray, ptr) == layout::ARR_PTR_OFF);
    assert!(std::mem::offset_of!(GcFloatArray, len) == layout::ARR_LEN_OFF);
    assert!(std::mem::offset_of!(GcFloatArray, cap) == layout::ARR_CAP_OFF);
};

/// Structured outcome of executing a Ril entry or test function.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FinishOutcome {
    Ok,
    Err(String),
    Panic(String),
    Exit(i32),
}

impl Runtime {
    pub fn new_with_stress(gc_stress: bool) -> Self {
        Self {
            gc: GcRuntime::new(gc_stress),
            ..Self::default()
        }
    }

    pub fn new_captured(gc_stress: bool) -> Self {
        Self {
            gc: GcRuntime::new(gc_stress),
            stdout_capture: Some(Vec::new()),
            stderr_capture: Some(Vec::new()),
            ..Self::default()
        }
    }

    pub fn set_argv(&mut self, args: Vec<String>) {
        self.argv_override = Some(args);
    }

    /// Forks a per-core worker `Runtime` with its own 64 KiB Immix TLAB, empty arena,
    /// and a shallow copy of read-only outer effect handlers for parallel branches (`Par::join`,
    /// `Conc::blocking`).
    pub(crate) fn fork_worker(&self) -> Self {
        let mut worker = Self {
            gc: self.gc.fork_worker(),
            clock_origin: self.clock_origin,
            ..Self::default()
        };
        worker
            .ctl
            .set_worker_handlers(self.ctl.clone_handler_stack());
        worker
    }

    /// Merges a finished worker's Immix TLAB blocks and GC allocations back into `self`.
    pub(crate) fn merge_worker(&mut self, worker: Self) {
        self.gc.merge_worker(worker.gc);
    }

    pub(crate) fn now_ms(&mut self) -> i64 {
        let origin = *self
            .clock_origin
            .get_or_insert_with(std::time::Instant::now);
        i64::try_from(origin.elapsed().as_millis()).unwrap_or(i64::MAX)
    }

    pub(crate) fn now_ns(&mut self) -> i64 {
        let origin = *self
            .clock_origin
            .get_or_insert_with(std::time::Instant::now);
        i64::try_from(origin.elapsed().as_nanos()).unwrap_or(i64::MAX)
    }

    pub(crate) fn begin_exit(&mut self, code: i32) {
        self.unwind_state = UnwindState::Exit(code);
        self.unwinding = UNWIND_EXIT;
    }

    pub(crate) fn begin_oom(&mut self) {
        self.unwind_state = UnwindState::Oom;
        self.unwinding = UNWIND_OOM;
    }

    pub(crate) fn take_unwind_raw(&mut self) -> (u8, UnwindState) {
        let code = self.unwinding;
        self.unwinding = UNWIND_NONE;
        let state = std::mem::replace(&mut self.unwind_state, UnwindState::None);
        (code, state)
    }

    pub(crate) fn restore_unwind_raw(&mut self, saved: (u8, UnwindState)) {
        self.unwinding = saved.0;
        self.unwind_state = saved.1;
    }

    pub(crate) fn take_oom(&mut self) -> bool {
        if self.unwinding == UNWIND_OOM || matches!(self.unwind_state, UnwindState::Oom) {
            self.unwinding = UNWIND_NONE;
            self.unwind_state = UnwindState::None;
            true
        } else {
            false
        }
    }

    pub fn raise(&mut self, message: impl Into<String>) {
        if matches!(self.unwind_state, UnwindState::Panic(_))
            || self
                .suspended
                .iter()
                .any(|state| matches!(state, UnwindState::Panic(_)))
        {
            eprintln!("[RT_ABORT:DOUBLE_PANIC]");
            std::process::abort();
        }
        self.unwind_state = UnwindState::Panic(message.into());
        self.unwinding = UNWIND_PANIC;
    }

    #[cfg_attr(miri, allow(dead_code))]
    pub(crate) fn begin_abort(&mut self) {
        self.unwind_state = UnwindState::Abort;
        self.unwinding = UNWIND_ABORT;
    }

    #[cfg_attr(miri, allow(dead_code))]
    pub(crate) fn begin_ctl_abort(&mut self, prompt_id: u64, op: u64, args: Value) {
        self.gc.pin(args);
        self.unwind_state = UnwindState::CtlAbort {
            prompt_id,
            op,
            args,
        };
        self.unwinding = UNWIND_CTL_ABORT;
    }

    #[cfg_attr(miri, allow(dead_code))]
    pub(crate) fn resume_ctl_abort(&mut self, prompt_id: u64, op: u64, args: Value) {
        self.unwind_state = UnwindState::CtlAbort {
            prompt_id,
            op,
            args,
        };
        self.unwinding = UNWIND_CTL_ABORT;
    }

    #[cfg_attr(miri, allow(dead_code))]
    pub(crate) fn take_ctl_abort(&mut self, prompt_id: u64) -> Option<(u64, Value)> {
        if matches!(
            self.unwind_state,
            UnwindState::CtlAbort { prompt_id: id, .. } if id == prompt_id
        ) {
            self.unwinding = UNWIND_NONE;
            if let UnwindState::CtlAbort { op, args, .. } =
                std::mem::replace(&mut self.unwind_state, UnwindState::None)
            {
                return Some((op, args));
            }
        }
        None
    }

    pub fn take_panic(&mut self) -> Option<String> {
        if matches!(self.unwind_state, UnwindState::Panic(_)) {
            self.unwinding = UNWIND_NONE;
            match std::mem::replace(&mut self.unwind_state, UnwindState::None) {
                UnwindState::Panic(msg) => Some(msg),
                _ => None,
            }
        } else {
            None
        }
    }

    pub(crate) fn take_unwind(&mut self) -> UnwindState {
        self.unwinding = UNWIND_NONE;
        std::mem::replace(&mut self.unwind_state, UnwindState::None)
    }

    pub(crate) fn enter_cleanup(&mut self) {
        let pending = self.take_unwind();
        self.suspended.push(pending);
    }

    pub(crate) fn leave_cleanup(&mut self) {
        if let Some(pending) = self.suspended.pop()
            && self.unwinding == UNWIND_NONE
        {
            match pending {
                UnwindState::None => {}
                UnwindState::Panic(msg) => {
                    self.unwind_state = UnwindState::Panic(msg);
                    self.unwinding = UNWIND_PANIC;
                }
                UnwindState::Abort => {
                    self.unwind_state = UnwindState::Abort;
                    self.unwinding = UNWIND_ABORT;
                }
                UnwindState::CtlAbort {
                    prompt_id,
                    op,
                    args,
                } => {
                    self.unwind_state = UnwindState::CtlAbort {
                        prompt_id,
                        op,
                        args,
                    };
                    self.unwinding = UNWIND_CTL_ABORT;
                }
                UnwindState::Exit(code) => {
                    self.unwind_state = UnwindState::Exit(code);
                    self.unwinding = UNWIND_EXIT;
                }
                UnwindState::Oom => {
                    self.unwind_state = UnwindState::Oom;
                    self.unwinding = UNWIND_OOM;
                }
            }
        }
    }

    pub fn finish_outcome(&mut self, value: Value) -> FinishOutcome {
        if let Some(message) = self.take_panic() {
            return FinishOutcome::Panic(message);
        }
        if let UnwindState::Exit(code) = self.take_unwind() {
            return FinishOutcome::Exit(code);
        }
        match self.gc.object(value) {
            Some(ObjRef::Tag1 {
                tag: crate::gc::TAG_ERR,
                payload,
            }) => {
                let message = match self.gc.object(payload) {
                    Some(ObjRef::Str(msg)) => msg.as_str().to_owned(),
                    _ => "invalid error result".to_owned(),
                };
                FinishOutcome::Err(message)
            }
            Some(ObjRef::TagN {
                tag: crate::gc::TAG_ERR,
                values,
            }) => {
                let message = values
                    .first()
                    .and_then(|&v| match self.gc.object(v) {
                        Some(ObjRef::Str(msg)) => Some(msg.as_str().to_owned()),
                        _ => None,
                    })
                    .unwrap_or_else(|| "invalid error result".to_owned());
                FinishOutcome::Err(message)
            }
            _ => FinishOutcome::Ok,
        }
    }

    pub fn finish(&mut self, value: Value) -> i32 {
        self.gc.report_stats_if_enabled();
        match self.finish_outcome(value) {
            FinishOutcome::Ok => 0,
            FinishOutcome::Panic(message) => {
                eprintln!("[RT_PANIC] {message}");
                1
            }
            FinishOutcome::Exit(code) => code,
            FinishOutcome::Err(message) => {
                eprintln!("{message}");
                1
            }
        }
    }

    pub fn finish_captured(mut self, value: Value) -> (i32, Vec<u8>, Vec<u8>) {
        let code = match self.finish_outcome(value) {
            FinishOutcome::Ok => 0,
            FinishOutcome::Panic(message) => {
                if let Some(buf) = &mut self.stderr_capture {
                    buf.extend_from_slice(format!("[RT_PANIC] {message}\n").as_bytes());
                }
                1
            }
            FinishOutcome::Exit(code) => code,
            FinishOutcome::Err(message) => {
                if let Some(buf) = &mut self.stderr_capture {
                    buf.extend_from_slice(format!("{message}\n").as_bytes());
                }
                1
            }
        };
        (
            code,
            self.stdout_capture.unwrap_or_default(),
            self.stderr_capture.unwrap_or_default(),
        )
    }

    pub(crate) fn checked(&mut self, result: Result<Value, &'static str>) -> Value {
        match result {
            Ok(value) => value,
            Err(message) => {
                self.raise(message);
                Value::UNIT
            }
        }
    }
}
