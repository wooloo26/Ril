use crate::{ObjRef, Value};

crate::__define_runtime_functions! {
    fn lrt_closure(rt, address: *const u8, arity: u64, environment: Value) -> Value {
        rt.gc.alloc_closure(address, arity, environment)
    }
    fn lrt_closure_address(rt, closure: Value, expected: u64) -> *const u8 {
        if let Some(ObjRef::Closure { function, arity, .. }) = rt.gc.object(closure) && arity == expected { function }
        else { rt.raise("invalid callable"); std::ptr::null() }
    }
    fn lrt_closure_environment(rt, closure: Value) -> Value {
        if let Some(ObjRef::Closure { environment, .. }) = rt.gc.object(closure) { environment }
        else { rt.raise("invalid callable"); Value::UNIT }
    }
    fn lrt_handler_push_fn(rt, op: u64, handler: Value) -> Value {
        crate::ctl::push_fn_handler(rt, op, handler);
        Value::UNIT
    }
    fn lrt_handler_push_fn_frame(rt, entries: Value) -> Value {
        crate::ctl::push_fn_frame(rt, entries);
        Value::UNIT
    }
    fn lrt_handler_pop(rt) -> Value {
        crate::ctl::pop_handler_frame(rt);
        Value::UNIT
    }
    fn lrt_handler_enter_fn(rt, op: u64) -> Value {
        crate::ctl::enter_fn_handler(rt, op)
    }
    fn lrt_handler_leave_fn(rt) -> Value {
        crate::ctl::leave_fn_handler(rt);
        Value::UNIT
    }
    fn lrt_call_fn_handler0(rt, op: u64) -> Value {
        crate::ctl::call_fn_handler0(rt, op)
    }
    fn lrt_call_fn_handler1(rt, op: u64, a0: Value) -> Value {
        crate::ctl::call_fn_handler1(rt, op, a0)
    }
    fn lrt_call_fn_handler2(rt, op: u64, a0: Value, a1: Value) -> Value {
        crate::ctl::call_fn_handler2(rt, op, a0, a1)
    }
    fn lrt_with_ctl(rt, entries: Value, body_thunk: Value) -> Value {
        crate::ctl::with_ctl(rt, entries, body_thunk)
    }
    fn lrt_with_ctl_fast(rt, entries: Value, body_thunk: Value) -> Value {
        crate::ctl::with_ctl_fast(rt, entries, body_thunk)
    }
    fn lrt_perform_ctl(rt, op: u64, args: Value) -> Value {
        crate::ctl::perform_ctl(rt, op, args)
    }
    fn lrt_perform_ctl0(rt, op: u64) -> Value {
        crate::ctl::perform_ctl0(rt, op)
    }
    fn lrt_perform_ctl1(rt, op: u64, a0: Value) -> Value {
        crate::ctl::perform_ctl1(rt, op, a0)
    }
    fn lrt_perform_ctl2(rt, op: u64, a0: Value, a1: Value) -> Value {
        crate::ctl::perform_ctl2(rt, op, a0, a1)
    }
    fn lrt_resume_ctl(rt, k: Value, arg: Value) -> Value {
        crate::ctl::resume_ctl(rt, k, arg)
    }
    fn lrt_abort_ctl(rt, k: Value) -> Value {
        crate::ctl::abort_ctl(rt, k)
    }
    fn lrt_draft_begin(rt, base: Value) -> Value {
        let result = rt.gc.draft_begin(base);
        rt.checked(result)
    }
    fn lrt_draft_read(rt, draft: Value) -> Value {
        let result = rt.gc.draft_read(draft);
        rt.checked(result)
    }
    fn lrt_draft_commit(rt, draft: Value) -> Value {
        let result = rt.gc.draft_commit(draft);
        rt.checked(result)
    }
    fn lrt_draft_abort(rt, draft: Value) -> Value {
        let result = rt.gc.draft_abort(draft).map(|()| Value::UNIT);
        rt.checked(result)
    }
}
