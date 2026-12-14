use crate::{GcRuntime, ObjRef, Value, gc::RootFrameHeader};

pub(crate) const UNWIND_NONE: u8 = 0;
pub(crate) const UNWIND_PANIC: u8 = 1;
pub(crate) const UNWIND_ABORT: u8 = 2;
pub(crate) const UNWIND_CTL_ABORT: u8 = 3;
pub(crate) const UNWIND_EXIT: u8 = 4;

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
}

#[derive(Default)]
#[repr(C)]
pub struct Runtime {
    pub unwinding: u8,
    pub gc: GcRuntime,
    unwind_state: UnwindState,
    suspended: Vec<UnwindState>,
    pub(crate) ctl: crate::ctl::State,
    clock_origin: Option<std::time::Instant>,
    pub(crate) procs: crate::sys::ProcTable,
    pub(crate) stdout_capture: Option<Vec<u8>>,
    pub(crate) stderr_capture: Option<Vec<u8>>,
    pub(crate) argv_override: Option<Vec<String>>,
}

const _: () = {
    assert!(std::mem::offset_of!(Runtime, unwinding) == 0);
    assert!(std::mem::offset_of!(Runtime, gc) == 8);
    assert!(std::mem::offset_of!(GcRuntime, top_frame) == 0);
    assert!(std::mem::offset_of!(GcRuntime, has_drafts) == 8);
    assert!(std::mem::offset_of!(RootFrameHeader, prev) == 0);
    assert!(std::mem::offset_of!(RootFrameHeader, count) == 8);
    assert!(std::mem::size_of::<RootFrameHeader>() == 16);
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
