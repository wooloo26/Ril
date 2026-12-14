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
        s::_.total += delta
        Array::push(mut s::_.entries, delta)
    }

    pub fn total(ref s: State) -> int {
        s::_.total
    }

    pub fn count(ref s: State) -> int {
        len(ref s::_.entries)
    }
}

fn run_batch(deltas: []int) -> int {
    let mut ledger = Ledger::create()
    recur 0..len(deltas) as i {
        Ledger::record(mut ledger, deltas[i])
        recur(i + 1)
    }
    Ledger::total(ref ledger) + Ledger::count(ref ledger)
}
```

---

## 2. Encapsulated Shared-Object Closures (`where` + Closure Record)

A constructor allocates a private `SharedObject`, defines operations in a trailing `where` block capturing that state via `&up(...)`, and returns a record of callables. Callers interact only with the returned record.

```ril
type Ledger = .{
    ^mut record: fn(int) &up -> (),
    ref total: fn() &up(ref) -> int,
    ref count: fn() &up(ref) -> int,
}

fn new_ledger() &capture -> new Ledger {
    let mut state = State.{ total: 0, entries: [] }

    Ledger.{
        record: append_entry,
        total: ref total,
        count: ref count,
    }
where
    type State = .{ var total: int, mut entries: []int }

    fn append_entry(delta: int) &up(^mut state) -> () {
        state.total += delta
        Array::push(mut state.entries, delta)
    }

    fn total() &up(ref state) -> int {
        state.total
    }

    fn count() &up(ref state) -> int {
        len(ref state.entries)
    }
}

fn run_batch(deltas: []int) -> int {
    let mut ledger = new_ledger()
    recur 0..len(deltas) as i {
        ledger.record(deltas[i])
        recur(i + 1)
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
    base |> derive(d) {
        d.total += delta
        Array::push(mut d.entries, delta)
    }
}

fn run_with_checkpoint(a: int, b: int) -> new (int, int) {
    let v0 = empty_ledger()
    let v1 = record_entry(v0, a)
    let v2 = record_entry(v1, b)
    (v1::_.total, v2::_.total)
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
    ^mut record: fn(int) &up -> (),
    ref total: fn() &up(ref) -> int,
    ref count: fn() &up(ref) -> int,
}

fn new_ledger() &capture -> new LedgerHandle {
    let mut state = State.{ total: 0, entries: [] }
    LedgerHandle.{ record: append_entry, total: ref total, count: ref count }
where
    type State = .{ var total: int, mut entries: []int }

    fn append_entry(delta: int) &up(^mut state) -> () {
        state.total += delta
        Array::push(mut state.entries, delta)
    }

    fn total() &up(ref state) -> int {
        state.total
    }

    fn count() &up(ref state) -> int {
        len(ref state.entries)
    }
}

fn record_all<T>(items: []T, to_delta: fn(T) @Ledger -> int) @Ledger -> () {
    recur 0..len(items) as i {
        Ledger::record(to_delta(items[i]))
        recur(i + 1)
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
        h::_.id * 64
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
