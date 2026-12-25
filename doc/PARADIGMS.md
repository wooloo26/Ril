# Ril Programming Paradigms

This document briefly introduces the main programming paradigms supported by Ril. For formal language rules, see the [Language Specification](SPEC.md).

| Paradigm | State Representation | Mechanism |
| --- | --- | --- |
| **1. Explicit Context Passing** | Record or `sub`-sealed nominal | Pass `mut`/`ref` state explicitly to module or `sub` functions |
| **2. Encapsulated Closures (`where`)** | Private local `SharedObject` | Capture state in `where` functions via `&up(...)` and return a record of callables |
| **3. Deeply Immutable + `derive`** | `let` / `let type` snapshots | Evolve immutable values with structural-sharing `derive` updates |
| **4. Effect-Scoped Ambient State** | Private local `SharedObject` behind `eff` | Declare state operations as an `eff`, compose functions with `@Eff`, handle locally with `with` |
| **5. Orthogonal Paradigms** | External effects, linear handles, refinements | `eff`/`with` services & `ctl`, `linear type` + `defer`, and static refinements / `recur` |

The first four sections implement the same small **ledger** to show how each state paradigm looks in practice.

---

## 1. Explicit Context Passing (C-Style, Closure-Free)

Data and operations stay separate: state lives in a record or `sub`-sealed nominal type and is passed explicitly via `mut` and `ref` parameters, with no closures or shared writers (`^mut`).

```ril
sub Ledger {
    pub type State(sub .{ var total: int, mut entries: []int })

    pub fn create() -> new State {
        State::(.{ total: 0, entries: [] })
    }

    pub fn record(mut s: State, delta: int) -> () {
        s._.total += delta
        Array::push(mut s._.entries, delta)
    }

    pub fn total(ref s: State) -> int {
        s._.total
    }

    pub fn count(ref s: State) -> int {
        len(ref s._.entries)
    }
}

fn run_batch(deltas: []int) -> int {
    let mut ledger = Ledger::create()
    recur in(let d, deltas) {
        Ledger::record(mut ledger, d)
    }
    Ledger::total(ref ledger) + Ledger::count(ref ledger)
}
```

---

## 2. Encapsulated Shared-Object Closures (`where` + Closure Record)

A constructor allocates a private `SharedObject`, captures it directly in short inline closures (`ref \-> ...` / `^mut \... -> ...`) or longer `where` functions via `&up(...)`, and returns a record of callables. Callers interact only with the returned record.

```ril
type Ledger = .{
    fn record(delta: int) &up(^mut) -> (),
    fn total() &up(ref) -> int,
    fn count() &up(ref) -> int,
}

fn new_ledger() &capture -> new Ledger {
    let mut state = State.{ total: 0, entries: [] }

    Ledger.{
        record: ^mut append_entry,
        total: ref \-> state.total,
        count: ref \-> len(ref state.entries),
    }
where
    type State = .{ var total: int, mut entries: []int }

    fn append_entry(delta: int) &up(mut state) -> () {
        state.total += delta
        Array::push(mut state.entries, delta)
    }
}

fn run_batch(deltas: []int) -> int {
    let mut ledger = new_ledger()
    recur in(let d, deltas) {
        ledger.record(d)
    }
    ledger.total() + ledger.count()
}
```

When a closure record captures only immutable `let` or `let type` values, its callable fields stay plain `fn(...) -> ...` without `&up` or `^mut`.

---

## 3. Deeply Immutable Values + `derive`

Domain state can be modeled as `let` snapshots or `let type` nominals—deeply immutable from construction, with no `mut`/`^mut`/`ref` modes or `&return(...)` clauses. State transitions use `derive` to apply confined path updates while leaving the original snapshot unchanged.

```ril
let type Ledger(.{ total: int, entries: []int })

fn empty_ledger() -> Ledger {
    Ledger::(.{ total: 0, entries: [] })
}

fn record_entry(base: Ledger, delta: int) -> Ledger {
    base |> derive(draft) {
        draft.total += delta
        Array::push(mut draft.entries, delta)
    }
}

fn run_with_checkpoint(a: int, b: int) -> new (int, int) {
    let v0 = empty_ledger()
    let v1 = record_entry(v0, a)
    let v2 = record_entry(v1, b)
    (v1._.total, v2._.total)
}
```

---

## 4. Effect-Scoped Ambient State (`eff` + `with`)

When a call tree shares a single mutable context across multiple functions or files, its operations can be declared as an `eff` instead of threading a `mut` parameter through every signature and call site. Whole-effect record binding (`with Ledger = expr`) plugs any record of direct `fn` handlers—including a §2 `where` closure handle—straight into the effect scope, keeping the public boundary pure and letting higher-order combinators compose without `^mut` aliasing conflicts.

```ril
eff Ledger {
    fn record(delta: int) -> ()
    fn total() -> int
    fn count() -> int
}

type LedgerHandle = .{
    fn record(delta: int) &up(^mut) -> (),
    fn total() &up(ref) -> int,
    fn count() &up(ref) -> int,
}

fn new_ledger() &capture -> new LedgerHandle {
    let mut state = State.{ total: 0, entries: [] }
    LedgerHandle.{
        record: ^mut append_entry,
        total: ref \-> state.total,
        count: ref \-> len(ref state.entries),
    }
where
    type State = .{ var total: int, mut entries: []int }

    fn append_entry(delta: int) &up(mut state) -> () {
        state.total += delta
        Array::push(mut state.entries, delta)
    }
}

fn record_all<T>(items: []T, to_delta: fn(T) @Ledger -> int) @Ledger -> () {
    recur in(let item, items) {
        Ledger::record(to_delta(item))
    }
}

fn record_scaled(deltas: []int, factor: int) @Ledger -> int {
    record_all(deltas, \d -> d * factor)
    Ledger::total() + Ledger::count()
}

fn run_batch(deltas: []int) -> int {
    with Ledger = new_ledger()
    record_scaled(deltas, 2)
}
```

---

## 5. Orthogonal Paradigms

### Algebraic Effects (`eff` / `with`)

Ambient services and resumable control flow can be declared as effects (`eff`) and supplied dynamically on the call stack with `with`:

```ril
eff Clock {
    fn now_ms() -> int
}

eff Audit {
    fn log(msg: str) -> ()
}

fn charge(amount: int) @Clock @Audit -> int {
    let ts = Clock::now_ms()
    Audit::log("ts={ts} amount={amount}")
    amount
}

fn run_test() -> new (int, []str) {
    let mut logs: []str = []
    let paid = with {
        Clock::now_ms = \-> 1700
        Audit::log = \msg -> Array::push(mut logs, msg)
        charge(50)
    }
    (paid, logs)
}
```

### Linear Resources (`linear type` + `defer`)

Because Ril never runs hidden destructors (whether under GC or `@no(gc)`), deterministic cleanup pairs must-consume `linear type` handles with LIFO `defer`:

```ril
sub FileHandle {
    pub linear type Handle(sub .{ id: int })

    pub fn open(id: int) -> Handle {
        Handle::(.{ id: id })
    }

    pub fn read_size(ref h: Handle) -> int {
        h._.id * 64
    }

    pub fn close(h: Handle) -> () {
        let Handle::(.{ id: _ }) = h
    }
}

fn inspect_file(id: int) -> int {
    let h = FileHandle::open(id)
    defer FileHandle::close(h)
    FileHandle::read_size(ref h)
}
```

### Refinements and Termination (`|>` / `recur`)

Zero-cost refinements express value and bounds invariants in types, and `recur` loops are checked for termination unless explicitly marked `recur @diverge`:

```ril
type Port(1..=65535)

fn sum_prefix(xs: []int, n |> 0..=Len<xs>) -> int {
    recur 0..n as i, 0 as acc {
        recur(i + 1, acc + xs[i])
    } else {
        acc
    }
}

fn default_port() -> Port {
    Port::(8080)
}
```

### Mixed GC and Zero-GC Code (`use @no(gc)`, `@no(...)`, `std/sys`)

Ril lets ordinary GC code and `@no(gc)` zero-GC code coexist in the same program without function coloring or lifetime annotations: performance-sensitive modules, embedded code, or standalone packages can opt out of GC allocation, host I/O, panics, aborts, or divergence at four granularities — package (`ril.toml` `no = [...]`), file (`use @no(gc)`), inline namespace (`sub Kernel { use @no(all) ... }`), or individual functions — while callers in GC code invoke `@no(gc)` functions directly. Zero-GC code retains Ril's core paradigms: flat value/composite returns (`Record`, `Tuple`, `Option`, `Result`, flat `Sum`, and flat `derive`), non-escaping and pure escaping closures, `eff fn` handlers, abort-only `ctl ... -> never` handlers with LIFO `defer` cleanup, fixed-size `[N]T` stack arrays, lexical `with Sys::Arena::scope(mut arena)` bump regions (`E0607` prevents escape), and packed linear `Sys::Buffer<T>` handles (`len`/`Len`/`InBounds` + proved `at`/`write`) paired with `defer`. See [TOOLCHAIN.md](TOOLCHAIN.md) for zero-GC targets/FFI and [INTERNALS.md](INTERNALS.md) for lowering details:

```ril
sub Kernel {
    use @no(gc)
    use std/sys

    type Point = .{ x: int |> U32, y: int |> U32 }

    eff Bail {
        ctl fail(code |> U8) -> never
    }

    fn make_adder(base |> U32) &capture -> fn(int |> U32) @no(gc) -> |> U32 {
        \x -> if x <= 100000 && base <= 100000 { base + x } else { 0 }
    }

    fn shift_point(base: Point, dx |> U32) -> Point {
        derive base {
            base.x = if base.x <= 100000 && dx <= 100000 { base.x + dx } else { base.x }
        }
    }

    pub fn run_sys() @io -> () {
        let add10 = make_adder(10)
        let moved = shift_point(.{ x: add10(5), y: 2 }, 7)

        let code = {
            with ctl Bail::fail = \c -> c
            let mut buf = Sys::Buf::alloc_or_exit<U8>(16, 0)
            defer Sys::Buf::free(buf)
            if moved.x > 20 {
                Bail::fail(1)
            }
            let n = Sys::Fmt::write_u32(mut buf, moved.x)
            if n > 0 {
                let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref buf, 0, n)
            }
            0
        }
        let _ = code
    }
}
```
