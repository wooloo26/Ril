#![no_main]

use lang_rt::{
    Runtime,
    ffi::{lrt_array, lrt_clone, lrt_equal, lrt_map_new, lrt_map_set},
    gc::Value,
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut rt = Runtime::new();
    let ptr = &raw mut rt;
    let map = unsafe { lrt_map_new(ptr) };
    let mut items = Vec::new();
    for chunk in data.chunks(2).take(64) {
        let k = Value::from_small_int(i64::from(*chunk.first().unwrap_or(&0))).raw();
        let v = Value::from_small_int(i64::from(*chunk.get(1).unwrap_or(&0))).raw();
        unsafe {
            let _ = lrt_map_set(ptr, map, k, v);
        }
        items.push(v);
    }
    let arr = unsafe { lrt_array(ptr, items.as_ptr(), items.len()) };
    let cloned = unsafe { lrt_clone(ptr, arr) };
    let eq = unsafe { lrt_equal(ptr, arr, cloned) };
    assert_eq!(eq, Value::TRUE.raw());
});
