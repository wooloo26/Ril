//! Native ABI for generated Ril code. Values are managed 64-bit handles.
//! A Runtime pointer belongs to one executing program. Generated code publishes
//! every managed value needed after a safepoint in its current root frame.

use crate::{ObjRef, Runtime, Value};

#[macro_export]
#[doc(hidden)]
macro_rules! __define_runtime_functions {
    ($(fn $name:ident($ctx:ident $(, $arg:ident: $ty:ty)*) $(-> $ret:ty)? $body:block)*) => {
        $(
            #[unsafe(no_mangle)]
            unsafe extern "C" fn $name(raw: *mut $crate::Runtime $(, $arg: $ty)*) $(-> $ret)? {
                // SAFETY: the caller owns the live context and calls runtime operations sequentially.
                let $ctx = unsafe { &mut *raw };
                $body
            }
        )*
        pub(super) const RUNTIME_FNS: &[(&str, *const u8)] = &[
            $((stringify!($name), $name as *const u8)),*
        ];
    };
}

mod access;
mod collections;
mod effects;
mod ops;
mod sys;

#[unsafe(no_mangle)]
extern "C" fn lrt_create() -> *mut Runtime {
    Box::into_raw(Box::new(Runtime::default()))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_finish(context: *mut Runtime, value: Value) -> i32 {
    // SAFETY: generated main passes the unique pointer returned by lrt_create exactly once.
    let mut runtime = unsafe { Box::from_raw(context) };
    runtime.finish(value)
}

pub(super) unsafe fn raw_bytes<'a>(data: *const u8, length: usize) -> &'a [u8] {
    // SAFETY: the module supplies an immutable static data symbol and its actual length.
    unsafe { std::slice::from_raw_parts(data, length) }
}

pub(super) fn borrow_str(rt: &Runtime, value: Value) -> Option<&str> {
    match rt.gc.object(value) {
        Some(ObjRef::Str(s)) => Some(s.as_str()),
        _ => None,
    }
}

pub(super) fn read_text(rt: &Runtime, value: Value) -> Result<String, &'static str> {
    borrow_str(rt, value)
        .map(str::to_owned)
        .ok_or("expected str")
}

pub fn symbols() -> Vec<(&'static str, *const u8)> {
    let mut all = vec![
        ("lrt_create", lrt_create as *const u8),
        ("lrt_finish", lrt_finish as *const u8),
    ];
    all.extend_from_slice(ops::RUNTIME_FNS);
    all.extend_from_slice(sys::RUNTIME_FNS);
    all.extend_from_slice(collections::RUNTIME_FNS);
    all.extend_from_slice(access::RUNTIME_FNS);
    all.extend_from_slice(effects::RUNTIME_FNS);
    all
}
