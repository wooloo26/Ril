#![no_main]

use lang_rt::{GcRuntime, Object, RtMap, Value};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let mut gc = GcRuntime::new(false);
    let mut map = RtMap::new();
    let mut items = Vec::new();
    for chunk in data.chunks(2).take(64) {
        let Some(k) = Value::from_small_int(i64::from(*chunk.first().unwrap_or(&0))) else {
            continue;
        };
        let Some(v) = Value::from_small_int(i64::from(*chunk.get(1).unwrap_or(&0))) else {
            continue;
        };
        let hash = gc.bisim_hash(k);
        if let Some(idx) = map.find_index(hash, |existing| existing == k) {
            if let Some(slot) = map.value_mut(idx) {
                *slot = v;
            }
        } else {
            map.push_new(hash, k, v);
        }
        items.push(v);
    }
    let map_val = gc.alloc(Object::Map(map));
    items.push(map_val);
    let arr = gc.alloc(Object::Array(items));
    gc.collect(vec![arr]);
    if let Ok(cloned) = gc.clone_graph(arr) {
        assert_eq!(gc.equal(arr, cloned).ok(), Some(true));
        assert_eq!(gc.bisim_hash(arr), gc.bisim_hash(cloned));
        gc.collect(vec![arr, cloned]);
    }
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
});
