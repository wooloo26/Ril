# Effects and Defer Compile-Fail Conformance Cases

Negative conformance cases verifying one-shot `ctl` continuation linearity and non-panicking `defer` cleanup rules from the [Ril Language Specification](../../doc/SPEC.md#effect-declarations-and-handlers).

## `ctl-reject-reuse`

```ril
-- @case ctl-reject-reuse compile-fail E0549 tier=T4 unit=bin
eff Ask {
    ctl get() -> int
}

fn main() -> () {
    let _ = with {
        ctl Ask::get = \k -> {
            let a = k(1)
            let b = k(2)
            -- ^ E0549
            a + b
        }
        Ask::get()
    }
}
```

## `panic-double-abort`

```ril
-- @case panic-double-abort compile-fail E0627 tier=T4 unit=bin
eff Boom {
    fn trigger() -> ()
}

fn run_boom() @Boom -> () {
    defer Boom::trigger()
    panic("first")
}

fn main() -> () {
    with Boom::trigger = \-> panic("second")
    -- ^ E0627
    run_boom()
}
```
