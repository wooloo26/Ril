# Canonical Diagnostic Backfill Conformance Cases

Compiler-independent negative cases covering canonical diagnostic codes from the [Diagnostic Error Codes Summary](../../doc/SPEC.md#diagnostic-error-codes-summary) that are not covered by legacy `tests/*.ril` suites.

## `e0311-impossible-narrowing`

```ril
-- @case e0311-impossible-narrowing compile-fail E0311 tier=T1 unit=lib
pub fn f(x: ?int) -> () {
    if x == None {
        if x != None {
        -- ^ E0311
            ()
        }
    }
}
```

## `e0314-wrong-argument-count`

```ril
-- @case e0314-wrong-argument-count compile-fail E0314 tier=T1 unit=lib
fn add(a: int, b: int) -> int {
    a + b
}

pub fn f() -> int {
    add(1)
    -- ^ E0314
}
```

## `e0324-non-indexable-record`

```ril
-- @case e0324-non-indexable-record compile-fail E0324 tier=T2 unit=lib
pub fn f() -> () {
    let r = .{ a: 1 }
    let i = 0
    let _ = r[i]
    -- ^ E0324
}
```

## `e0333-effect-in-composite-type`

```ril
-- @case e0333-effect-in-composite-type compile-fail E0333 tier=T0 unit=lib
pub fn f(x: (int @io, str)) -> () {
-- ^ E0333
    let _ = x
}
```

## `e0340-wrong-generic-arity`

```ril
-- @case e0340-wrong-generic-arity compile-fail E0340 tier=T1 unit=lib
pub fn f(x: Option<int, str>) -> () {
-- ^ E0340
    let _ = x
}
```

## `e0352-direct-string-indexing`

```ril
-- @case e0352-direct-string-indexing compile-fail E0352 tier=T1 unit=lib
pub fn f() -> () {
    let _ = "abc"[0]
    -- ^ E0352
}
```

## `e0355-non-iterable-for-target`

```ril
-- @case e0355-non-iterable-for-target compile-fail E0355 tier=T1 unit=lib
pub fn f() -> () {
    for "abc" as c {
    -- ^ E0355
        let _ = c
    }
}
```

## `e0358-invalid-meta-type-kind`

```ril
-- @case e0358-invalid-meta-type-kind compile-fail E0358 tier=T5 unit=lib
use std/meta

pub fn f() -> () {
    let _ = meta Meta::fields(<int>)
    -- ^ E0358
}
```

## `e0403-var-parameter-prohibited`

```ril
-- @case e0403-var-parameter-prohibited compile-fail E0403 tier=T0 unit=lib
pub fn bad_var(var x: int) -> () {
-- ^ E0403
    x = 1
}
```

## `e0613-value-effect-annotation`

```ril
-- @case e0613-value-effect-annotation compile-fail E0613 tier=T0 unit=lib
pub fn f() -> () {
    let x: str @io = "hi"
    -- ^ E0613
    let _ = x
}
```
