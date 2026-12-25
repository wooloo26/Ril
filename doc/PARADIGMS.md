# Ril Programming Paradigms

A short guide to the main ways of structuring code in Ril. For full language rules, see [SPEC.md](SPEC.md).

| Paradigm | State shape | How it works |
| :--- | :--- | :--- |
| **1. Explicit context passing** | Record or `sub`-sealed nominal | Pass `mut` and `ref` state directly to module or `sub` functions |
| **2. Encapsulated closures (`where`)** | Private local object | Capture state via `&up(...)` in `where` helpers and return a record of functions |
| **3. Immutable values + `derive`** | `let` / `let type` snapshots | Update immutable values through local `derive` drafts |
| **4. Effect-scoped state** | Local state behind `eff` | Declare operations as an `eff`, compose with `@Eff`, wire locally with `with` |
| **5. Orthogonal tools** | Effects, linear handles, proofs, `@no(gc)` | Capability effects, `linear type` + `defer`, refinements + `recur`, and mixed GC / `@no(gc)` |

Sections 1 to 4 build the same small **ledger** so you can compare the four state styles side by side.

## 1. Explicit context passing

Keep data and functions separate. State lives in a `sub`-sealed nominal type and is passed explicitly via `mut` and `ref`, with no closures and no `^mut`.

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

## 2. Encapsulated closures (`where`)

Allocate private state inside a constructor, capture it in inline closures or `where` helpers via `&up(...)`, and return a record of callables. Callers only see the returned interface.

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

If a closure record only captures immutable `let` or `let type` values, its fields stay plain `fn(...) -> ...` without `&up` or `^mut`.

## 3. Immutable values and `derive`

Model domain state with `let type` so it is deeply immutable from creation, with no `mut`, `ref`, `^mut`, or `&return(...)` annotations. Apply transitions with `derive` so the edits read like normal local code while leaving earlier snapshots untouched.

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

## 4. Effect-scoped state (`eff` and `with`)

When several functions share one context across a call tree, declare its operations as an `eff` instead of threading a `mut` argument everywhere. Wire handlers locally with `with` (or plug in a whole closure record from section 2 with `with Ledger = new_ledger()`), keeping the public boundary pure and avoiding `^mut` aliasing conflicts in higher-order code.

```ril
eff Ledger {
    fn record(delta: int) -> ()
    fn total() -> int
    fn count() -> int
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
    let mut state = State.{ total: 0, entries: [] }
    with Ledger = .{
        record: ^mut \delta -> {
            state.total += delta
            Array::push(mut state.entries, delta)
        },
        total: ref \-> state.total,
        count: ref \-> len(ref state.entries),
    }
    record_scaled(deltas, 2)
where
    type State = .{ var total: int, mut entries: []int }
}
```

## 5. Orthogonal tools

### Capability effects (`eff` and `with`)

Declare external services or resumable control flow as effects and bind them on the call stack with `with`, making tests plain in-memory handlers instead of mocks:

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

### Linear resources (`linear type` and `defer`)

Because Ril never runs hidden destructors (under GC or `@no(gc)`), pair must-consume `linear type` handles with LIFO `defer`:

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

### Refinements and terminating `recur`

Put bounds and value invariants directly in types (`|>`). `recur` makes terminating loops natural to write and checks termination by default unless marked `recur @diverge`:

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

### Mixed GC and `@no(gc)` code

Ordinary GC code and `@no(gc)` code can live in the same program with clear boundaries and no function coloring or lifetimes. You can opt out of GC, dynamic allocation, host I/O, panics, aborts, or divergence per package (`ril.toml`), file (`use @no(gc)`), `sub`, or function, while keeping flat composites, `derive`, closures, `eff fn`, abort-only `ctl`, stack arrays, arena boundary functions (`Sys::Arena::{fixed, frame, scoped, in_region}`), and linear `Sys::Buffer<T>` handles. See [TOOLCHAIN.md](TOOLCHAIN.md) for targets and [INTERNALS.md](INTERNALS.md) for lowering details:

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
            match Sys::Fmt::write_u32(mut buf, moved.x) {
                Ok(n) -> {
                    let _ = Sys::Io::write_bytes(Sys::STDOUT_FD, ref buf, 0, n)
                }
                Err(_) -> ()
            }
            0
        }
        let _ = code
    }
}
```

### Structured data parallelism and synchronization (`Par`, `Sync`)

Combine `Array::with_split_mut` and `Par::join` for race-free divide-and-conquer parallelism without lifetimes, and use `Sys::Atomic`, `Sync::Mutex` (`@no(Suspend, panic)`), and `Sync::Channel::bounded` for portable cross-thread coordination across both GC and `@no(gc)` code:

```ril
use std/par
use std/sync

fn par_scale(mut xs: [n]int, factor: int) @no(Suspend) -> () {
    let m = len(ref xs)
    if m <= 16 {
        recur 0..m as i {
            xs[i] = xs[i] * factor
            recur(i + 1)
        }
    } else {
        let mid = m / 2
        Array::with_split_mut(mut xs, mid, \mut left, mut right -> {
            let _ = Par::join(
                \-> par_scale(mut left, factor),
                \-> par_scale(mut right, factor),
            )
            ()
        })
    }
}

type Counter = .{ var total: int }

fn parallel_demo() @io -> int {
    with Sync::with_host()
    let mut xs = [1, 2, 3, 4]
    par_scale(mut xs, 2)
    let mtotal = match Sync::Mutex::scoped(Counter.{ total: 0 }, \m -> {
        let _ = Par::join(
            \-> Sync::Mutex::lock(m, \mut c -> { c.total += 10 }),
            \-> Sync::Mutex::lock(m, \mut c -> { c.total += 20 }),
        )
        Sync::Mutex::get(m).total
    }) {
        Ok(v) -> v
        Err(_) -> 0
    }
    xs[0] + mtotal
}
```

### Structured concurrency, `SharedCell`, and zero-copy `Ring` I/O

Use `std/conc` (`Conc::scope`, `Conc::spawn`, `Conc::join`, `Conc::race`, `Conc::blocking`) for structured M:N fiber concurrency with automatic LIFO `defer` cancellation on scope exit or race loss, `Sync::SharedCell` (`@gc`) for lock-free RCU snapshot updates via `derive`, and `std/ring` (`linear Ring::IoOp`) for zero-copy asynchronous DMA/file I/O that works identically in `@no(gc, alloc)` and GC code:

```ril
use std/conc
use std/sync
use std/time

type Stats = .{ var hits: int }

fn simulated_race_demo() -> int {
    with Sync::fence = \-> ()
    let stats = Sync::SharedCell::create(Stats.{ hits: 0 })
    Conc::sim(2026, 0, \-> {
        let winner = Conc::race(
            \-> {
                defer {
                    let _ = Sync::SharedCell::update(stats, \s -> (
                        derive(s, d) { d.hits += 1 },
                        (),
                    ))
                }
                Time::sleep_ms(500)
                1
            },
            \-> {
                Time::sleep_ms(100)
                42
            },
        )
        let out = match winner {
            Conc::Winner::Second(v) -> v
            Conc::Winner::First(v) -> v
        }
        out + Sync::SharedCell::load(stats).hits
    })
}
```
