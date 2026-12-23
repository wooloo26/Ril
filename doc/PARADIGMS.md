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

Because GC reclamation never runs user code, deterministic cleanup pairs must-consume `linear type` handles with LIFO `defer`:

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

### Zero-GC Systems Subset (`@no(...)`, `std/sys`, `--target c` & Safe `decl c`)

Hot paths, standalone zero-GC native binaries (`runtime = "nogc"`), and portable C11 targets (`--target c`, which locks `runtime = "nogc"` and emits strict C11 paired with `ril_nogc_rt.h`) can opt out of GC allocation, panics, aborts, divergence, or specific effects using `@no(Eff::Runtime)`, `@no(all)`, or `sub Kernel @no(Eff::Runtime)` without function coloring or lifetime annotations. Fixed-width range aliases (`U8`–`U64`, `I8`–`I64`), fixed-size stack `[N]T` arrays over immediate scalars (`N <= 512`), explicit lexical `with Sys::Arena::scope(mut arena)` bump regions for dynamic `[]T` and flat composites (`E0607` prevents escape), packed linear `std/sys` buffers (unified with `len`/`Len`/`InBounds` + proved `at`/`write`) and arenas paired with `defer`, and safe zero-shortcut `decl c` FFI (`*.decl.h` + `*.ffi.c`, transactional `mut` rollback, `Ffi::Fault`, and generation-checked `Ffi::Handle`) compile with zero GC overhead:

```ril
use std/sys

sub Kernel @no(all) {
    use std/sys

    pub fn crc_step(acc |> U32, byte |> U8) -> |> U32 {
        Sys::Bits::wrapping_add_u32(Sys::Bits::rotl_u32(acc, 5), byte)
    }
}

fn run_sys() @io @no(Eff::Runtime) -> () {
    let mut arena = Sys::Arena::create_or_exit(4096)
    defer Sys::Arena::free(arena)

    let total: int |> U32 = {
        with Sys::Arena::scope<U32>(mut arena)
        let mut xs: []U32 = []
        Array::push(mut xs, Kernel::crc_step(1, 7))
        if len(ref xs) == 1 { xs[0] } else { 0 }
    }

    let mut buf = Sys::Buf::alloc_or_exit<U8>(16, 0)
    defer Sys::Buf::free(buf)
    let n = Sys::Fmt::u32_into_buf(mut buf, total)
    if n > 0 {
        let _ = Sys::Io::write_buf(Sys::STDOUT_FD, ref buf, 0, n)
    }
}
```
