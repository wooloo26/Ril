# Static Proof Compile-Fail Conformance Cases

Negative conformance cases verifying static bounds, aliasing, `defer`, map-membership, and `f64` domain proof obligations from the [Ril Language Specification](../../doc/SPEC.md#static-proofs).

## `index-unproved`

```ril
-- @case index-unproved compile-fail E0362 tier=T3 unit=lib
pub fn bad_read(xs: []int, i: int) -> int {
    xs[i]
    -- ^ E0362
}
```

## `proof-invalidated-on-pop`

```ril
-- @case proof-invalidated-on-pop compile-fail E0362 tier=T3 unit=lib
pub fn stale_after_pop(mut xs: []int) -> int {
    if len(ref xs) >= 2 {
        let _ = Array::pop(mut xs)
        xs[1]
        -- ^ E0362
    } else {
        0
    }
}
```

## `proof-invalidated-through-call`

```ril
-- @case proof-invalidated-through-call compile-fail E0362 tier=T3 unit=lib
fn shrink(mut xs: []int) -> () {
    Array::clear(mut xs)
}

pub fn read_after_clear(mut xs: []int) -> int {
    if len(ref xs) > 0 {
        shrink(mut xs)
        xs[0]
        -- ^ E0362
    } else {
        0
    }
}
```

## `proof-invalidated-on-possible-key-removal`

```ril
-- @case proof-invalidated-on-possible-key-removal compile-fail E0362 tier=T3 unit=lib
pub fn stale_map_key(mut m: [str: int], other: str) -> int {
    m["k"] = 1
    let _ = Map::remove(mut m, other)
    m["k"]
    -- ^ E0362
}
```

## `proof-alias-invalidates-bounds`

```ril
-- @case proof-alias-invalidates-bounds compile-fail E0362 tier=T3 unit=lib
pub fn aliased_pop() -> int {
    let mut base = [1, 2, 3]
    let ^mut shared = base
    let ^mut alias = ^mut shared
    let _ = Array::pop(mut alias)
    if len(ref shared) >= 2 {
        let _ = Array::pop(mut alias)
        shared[1]
        -- ^ E0362
    } else {
        Array::push(mut shared, 9)
        0
    }
}
```

## `proof-alias-invalidates-across-loop`

```ril
-- @case proof-alias-invalidates-across-loop compile-fail E0362 tier=T3 unit=lib
pub fn aliased_loop_pop() -> int {
    let mut base = [10, 20, 30]
    let ^mut a = base
    let ^mut b = ^mut a
    if len(ref a) >= 2 {
        recur 0..2 as i..end, 0 as acc {
            if i < end {
                let v = a[1]
                -- ^ E0362
                let _ = Array::pop(mut b)
                recur((i + 1)..end, acc + v)
            } else {
                acc
            }
        }
    } else {
        0
    }
}
```

## `proof-defer-invalidates-bounds`

```ril
-- @case proof-defer-invalidates-bounds compile-fail E0362 tier=T4 unit=lib
pub fn defer_clears_array() -> int {
    let mut xs = [10, 20]
    if len(ref xs) >= 1 {
        recur 0..2 as i..end, 0 as acc {
            if i < end {
                defer Array::clear(mut xs)
                let v = xs[0]
                -- ^ E0362
                recur((i + 1)..end, acc + v)
            } else {
                acc
            }
        }
    } else {
        0
    }
}
```

## `proof-f64-finite-is-not-unit-interval`

```ril
-- @case proof-f64-finite-is-not-unit-interval compile-fail E0323 tier=T3 unit=lib

fn need_unit(x: f64 |> UnitInterval) -> f64 {
    x
}

pub fn reject_arbitrary_finite(x: f64 |> Finite) -> f64 {
    need_unit(x)
    -- ^ E0323
}
```
