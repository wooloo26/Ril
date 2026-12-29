# Ril Guide and Paradigms

A concise, code-first guide to Ril's mental model, core features, state paradigms, and standard library. For formal grammar, complete static rules, package targets, and all 143 diagnostic codes, see [SPEC.md](SPEC.md).

---

## 1. Mental model (Ril vs. Rust)

Ril uses familiar keywords (`let`, `mut`, `ref`, `match`) with **different semantics** from Rust. Do not project ownership, borrowing, lifetimes, moves, or `Drop` onto Ril:

| Rust concept | Ril reality |
| :--- | :--- |
| Ownership & lifetimes (`'a`) | **No memory ownership or lifetimes.** Access modes govern static read/write authority, not allocation or deallocation. |
| `&T` / `&mut T` reference types | `ref`, `mut`, `^mut` are **access modes** (no `*x`, no pointer types). Declarations prefix `ref fn` / `mut fn` / `^mut fn` when observing, mutating, or sharing; in signatures, `&up`/`&env`/`&no(up)`/`&detach`/`&..`/`@&` are **state clauses** and `-> new(...)` / `ref(...)` / `^mut(...)` / `via(...)` express return provenance. |
| Move semantics | Plain `let y = x` shares a deeply immutable snapshot without invalidating `x`. `new` marks an unbound newly created writable (`Writable`) value (plus scope-exit promotion of pinned `let mut` locals and single-capturer closures). |
| Affine `Drop` destructors | Reclamation never runs user code (under GC or `@no(gc)`). Deterministic cleanup uses LIFO `defer` paired with must-consume `linear` types (`linear type nom` / `linear type sum`, `E0625`). |
| `for` / `while` / `loop` | Single construct `recur` (`recur in(xs) as x`, `recur lo..hi as i, acc`, `recur @diverge`, and constant-stack `return recur target(...)` tail jumps across self-recursion, `where` siblings, or same-module top-level functions), checked for termination by default (`E0709`). |
| `struct` / `enum` / `trait` | Unified `type` family: transparent aliases & erased type functions (`type`, `type fn`, including `-> type nom \| sum` and mapped `<sum { ... }>`), nominal wrappers (`type nom`, `T::(...)` / `._`), algebraic & type-indexed GADT sums (`type sum`, `S::Case(...) -> S<...>`), `sub`/`pkg` visibility (`type(sub) nom`, `type(sub) sum`), and `linear type nom` / `linear type sum`. |
| Exceptions / `async` coloring | One-shot algebraic effects (`eff`, `@ctl`, `Ctl<fn(...) -> ...>`, `with`, `with fn`, `@with(...)`), dynamically dispatched along the stack; fallible values `!<T, E>` must be inspected (`E0720`). |
| GC vs. manual memory worlds | **Uncolored mixing**: ordinary code uses GC automatically; `@no(gc)` / `@no(alloc)` opt out per function, `sub`, file (`@no(gc)`), or package (`ril.toml`) while sharing one language. |

---

## 2. Core feature cheat sheet

### Bindings, access modes, `new`, `via`, and `derive`

- `let` pins a slot; `var` allows slot reassignment (must be reassigned). Plain bindings hold deeply immutable snapshots.
- `ref` observes read-only (`ref fn`, `-> ref(x) T` attenuating to deeply immutable on immutable inputs, e.g. `Array::first`/`Array::last`); `mut` grants unshared write access (also written at call sites and on `mut fn` headers); `^mut` acknowledges retained shared writers (`^mut fn`, `-> new(^mut x)` / `-> ^mut(x)`). Tuples and multi-arg sum variants admit per-slot `mut`/`^mut`/`ref`/`via` modes (e.g. `Map::pop_entry -> via(map) ?(K, via V)`).
- `via` binds a static mode template and `-> via(x | y) T` forwards the caller's mode/provenance from the named source parameter(s).
- `-> new` is written only on writable (`Writable(T)`) return types (`-> new(...)` names only live `ref`/`^mut` contained sources, never immutable-only parameters); records and nominals without `var`/`mut`/`^mut` fields or inherently live callables/members are deeply immutable by default and return plain `T`.
- `&env` marks functions that escape a live (mutable/shared/ref) closure environment; pure immutable captures need no `&env`.
- `derive` edits an immutable snapshot through a confined mutable draft, leaving the base unchanged and re-verifying invariants on exit.

```ril
type Box = .{ var n: int }

fn first_elem<T>(via xs: []T |> NonEmpty) -> via(xs) T {
    xs[0]
}

mut fn bump(mut b: Box, delta: int) -> () {
    b.n += delta
}

fn modes_demo() -> (int, int) {
    let snap = Box.{ var n: 10 }
    let next = snap |> derive(d) { d.n += 5 }
    let mut live = Box.{ var n: 1 }
    bump(mut live, 2)
    let arr = [Box.{ var n: 3 }]
    let ref head = first_elem(ref arr)
    (snap.n + next.n, live.n + head.n)
}
```

### Types, `type nom`, `type sum`, `sub`/`pkg` visibility, and `linear` types

- Records attach `.{ ... }`; nominal wrappers (`type nom`) wrap with tight `T::(...)` and unwrap with postfix `._`; algebraic sums (`type sum`) qualify variants as `Sum::Case(...)` (prelude `Some`, `None`, `Ok`, `Err`) and support pure GADT variant indices (`Case(...) -> Sum<Concrete>`) with bidirectional narrowing and unreachable-variant pruning.
- Generative nominal and mapped sum constructors unify under `type fn`: `type fn Name<...> -> [linear] type[(sub|pkg)] nom { <Rep> }` and `type fn Name<...> -> [linear] type[(sub|pkg)] sum { <sum { in(...) as c -> (c.tag) }> }`.
- Outer `sub` (`type(sub) nom T(...)`, `type(sub) sum S { ... }`) seals a nominal payload, root record field, or sum outside its defining file/`sub`; outer `pkg` seals outside the defining package (`E0308`).
- Nominal and record types without `var`, `mut`, or `^mut` fields are deeply immutable by default (`!Writable`), so they are constructed and returned as plain values without `-> new`.
- `linear type nom` and `linear type sum` enforce explicit consumption on every path (`E0625`), while still allowing call-scoped `ref`/`mut` access, unconditional `defer` cleanup, and guarded `defer(x) body` (which disarms statically at zero cost if `x` is consumed or returned early).

```ril
type nom Tag(.{ label: str })

sub Handle {
    pub linear type(sub) nom Fd(.{ raw: int })

    pub fn open(raw: int) -> Fd {
        Fd::(.{ raw })
    }

    pub ref fn id(ref fd: Fd) -> int {
        fd._.raw
    }

    pub fn close(fd: Fd) -> () {
        let Fd::(.{ raw: _ }) = fd
    }
}

fn nominal_demo() -> (str, int) {
    let tag = Tag::(.{ label: "ok" })
    let fd = Handle::open(3)
    defer Handle::close(fd)
    (tag._.label, Handle::id(ref fd))
}
```

### Effects, `with`, `with fn`, `Ctl<fn(...) -> ...>`, and `@no(...)`

- `eff` declares direct `fn` ops and one-shot delimited `@ctl` ops (`fn op(...) @ctl -> ...`). `@io` is the sole built-in system effect.
- `with [@ctl] Eff::op = expr` and `with { ... }` (multi-arm handler group) are statements governing the rest of the enclosing block; wrap in `{ with ...; body }` to limit scope.
- `with fn` declares a reusable scoped handler (`pub with fn host() @io @with(Console) -> ()`) invoked via `with Io::host()` (and optionally binding a scoped capability via `with Task::scope() as mut scope`); `@with(...)` composes handler bundles in signatures.
- A `@ctl` arm receives a `sub`-sealed linear handle `k: Ctl<fn(...) -> R>`, discharged once by `Ctl::resume(k)` / `Ctl::resume(k, val)` or `Ctl::unwind(k)` (direct `k(...)` fails `E0338`). Abort-only `fn op(...) @ctl -> never` omits `k`.
- Open polymorphism uses `@..` (effects), `&..` (state), or `@&` (both); implicit behaviors (`gc`, `alloc`, `ctl`, `block`, `panic`, `abort`, `diverge`) are inferred interprocedurally and restricted via `@no(...)` or transparent `eff` behavior aliases (`eff Managed = gc + ctl + panic`).

```ril
eff Managed = gc + ctl + panic

eff Emit {
    fn send(v: int) @ctl -> ()
}

fn collect_two() -> new []int {
    let mut out: []int = []
    {
        with @ctl Emit::send = \v, k -> {
            Array::push(mut out, v)
            if len(ref out) < 2 { Ctl::resume(k) } else { Ctl::unwind(k) }
        }
        Emit::send(10)
        Emit::send(20)
        Emit::send(30)
    }
    out
}

fn pure_add(a: U32, b: U32) @no(Managed) -> int {
    a + b
}
```

### Three phases (`fn` / `meta` / erased `type`), refinements, and `recur`

- `fn` runs at runtime; `meta fn` / `meta let` run at compile time (entered via `meta expr`, `meta if`, `meta match <T>`, `meta recur`); erased `type` predicates/functions verify refinements (`|>`) and `where` contracts with zero runtime cost.
- `xs[i]` requires a static bounds proof (`InBounds<xs>`); unchecked access uses `xs?[i]` returning `?T`.
- `recur` checks termination by default; intentionally unbounded loops must write `recur @diverge`. Named functions, `where` siblings, and same-module top-level state machines can also jump in constant stack space via `return recur target(args...)`, clearing call-stack `@abort` on pure tail-jump cycles.

```ril
type nom Port(1..=65535)

meta fn type_tag<T>(t: type<T>) -> str {
    meta match t {
        <int> -> "int"
        _ -> Meta::type_name(t)
    }
}

fn sum_prefix(xs: []int, n: 0..=Len<xs>) -> int {
    recur 0..n as i, 0 as acc {
        recur(i + 1, acc + xs[i])
    } else {
        acc
    }
}

fn phases_demo() -> (Port, str, int) {
    let p = Port::(8080)
    let tag = meta type_tag(<int>)
    let xs = [2, 4, 6]
    (p, tag, sum_prefix(xs, 2))
}
```

### Proof obligations: idioms and anti-patterns

When the static prover reports `E0323` (unproved refinement), `E0362` (unproved index/slice/key), or `@no(gc)` `E0628` (unproved 64-bit integer bound), choose one of three canonical resolutions:

1. **Push the contract to the signature** (default for internal helpers): tighten parameter types/refinements (`i |> InBounds<xs>`, `a: U16`), range types (`0..=65535`), or `where` preconditions so callers discharge the proof statically.
2. **Expose fallibility in the return type** (default at public or untrusted boundaries): use checked access (`xs?[i]`, `m?[k]`), `?T`, or `!<T, E>` and propagate with `?`.
3. **Use explicit domain arithmetic** when saturation or wrap-around is part of the specification (`Bits` wrapping/saturating ops in `std/bits`, `Int::clamp` / `Float::clamp`, explicit `Int` / `Float` conversions).

**Avoid proof-silencing anti-patterns** — never fabricate dummy runtime branches just to satisfy the solver:
- Do not write `if i < len(xs) { xs[i] } else { 0 }` or `xs?[i] ?? 0` when an out-of-bounds index is a caller bug.
- Do not invent arbitrary magic caps (`if x <= 100000 { a + x } else { 0 }`) to silence `@no(gc)` overflow proofs; bound parameters accurately or use `Bits`.
- Do not write leading `if cond { panic(...) }` guards on private helpers when a refinement or `where` precondition expresses the same invariant statically (flagged by `prefer_precondition_over_panic_guard`).

```ril
fn elem_at_checked(xs: []int, i |> InBounds<xs>) -> int {
    xs[i]
}

fn elem_at_boundary(xs: []int, i: int) -> ?int {
    xs?[i]
}

fn proof_idioms_demo() -> int {
    let xs = [10, 20, 30]
    let a = elem_at_checked(xs, 1)
    let b = elem_at_boundary(xs, 9) ?? 0
    a + b
}
```

---

## 3. Four state paradigms (Ledger comparison)

| Paradigm | State shape | When to prefer |
| :--- | :--- | :--- |
| **1. Explicit context passing** | Record or `sub`-sealed nominal | Default choice: direct `mut`/`ref` data flow, zero closures, zero `^mut` |
| **2. Encapsulated closures (`where`)** | Private local object | Object-style capability handle returning a record of `ref` / `mut` / `^mut` callable fields |
| **3. Immutable values + `derive`** | Immutable `let` snapshots | Value-oriented domain state, checkpoints, snapshots, and `SharedCell` |
| **4. Effect-scoped state (`eff` + `with`)** | Local state behind `eff` | Context shared across deep call trees or higher-order callbacks |

### 3.1 Explicit context passing

```ril
sub Ledger {
    pub type(sub) nom State(.{ var total: int, mut entries: []int })

    pub fn create() -> new State {
        State::(.{ var total: 0, mut entries: [] })
    }

    pub mut fn record(mut s: State, delta: int) -> () {
        s._.total += delta
        Array::push(mut s._.entries, delta)
    }

    pub ref fn total(ref s: State) -> int {
        s._.total
    }

    pub ref fn count(ref s: State) -> int {
        len(ref s._.entries)
    }
}

fn run_batch(deltas: []int) -> int {
    let mut ledger = Ledger::create()
    recur in(deltas) as d {
        Ledger::record(mut ledger, d)
    }
    Ledger::total(ref ledger) + Ledger::count(ref ledger)
}
```

### 3.2 Encapsulated closures (`where`)

```ril
type Ledger = .{
    ^mut record: fn(delta: int) &up -> (),
    ref total: fn() &up(ref) -> int,
    ref count: fn() &up(ref) -> int,
}

fn new_ledger() &env -> new Ledger {
    let mut state = State.{ var total: 0, mut entries: [] }

    Ledger.{
        ^mut record: append_entry,
        ref total: \-> state.total,
        ref count: \-> len(ref state.entries),
    }
where
    type State = .{ var total: int, mut entries: []int }

    mut fn append_entry(delta: int) &up(mut state) -> () {
        state.total += delta
        Array::push(mut state.entries, delta)
    }
}

fn run_batch(deltas: []int) -> int {
    let mut ledger = new_ledger()
    recur in(deltas) as d {
        ledger.record(d)
    }
    ledger.total() + ledger.count()
}
```

### 3.3 Immutable values and `derive`

```ril
type nom Ledger(.{ total: int, entries: []int })

fn empty_ledger() -> Ledger {
    Ledger::(.{ total: 0, entries: [] })
}

fn record_entry(base: Ledger, delta: int) -> Ledger {
    base |> derive(draft) {
        draft.total += delta
        Array::push(mut draft.entries, delta)
    }
}

fn run_with_checkpoint(a: int, b: int) -> (int, int) {
    let v0 = empty_ledger()
    let v1 = record_entry(v0, a)
    let v2 = record_entry(v1, b)
    (v1._.total, v2._.total)
}
```

### 3.4 Effect-scoped state (`eff` and `with`)

```ril
eff Ledger {
    fn record(delta: int) -> ()
    fn total() -> int
    fn count() -> int
}

fn record_all<T>(items: []T, to_delta: fn(T) @Ledger -> int) @Ledger -> () {
    recur in(items) as item {
        Ledger::record(to_delta(item))
    }
}

fn record_scaled(deltas: []int, factor: int) @Ledger -> int {
    record_all(deltas, \d -> d * factor)
    Ledger::total() + Ledger::count()
}

fn run_batch(deltas: []int) -> int {
    let mut state = State.{ var total: 0, mut entries: [] }
    with Ledger = .{
        ^mut record: \delta -> {
            state.total += delta
            Array::push(mut state.entries, delta)
        },
        ref total: \-> state.total,
        ref count: \-> len(ref state.entries),
    }
    record_scaled(deltas, 2)
where
    type State = .{ var total: int, mut entries: []int }
}
```

---

## 4. Systems, `@no(gc)`, and concurrency

### Mixed GC and `@no(gc)` code (Shared Language Guarantee)

Ordinary GC code and `@no(gc)` code mix freely without function coloring. Opt out per package (`ril.toml`), file (`@no(gc)`), `sub`, or function.

**Shared language guarantee**: Everything outside the five heap/suspension boundaries below works **identically** in GC, `@no(gc)`, and `@no(alloc)` code — including all access modes (`let`/`var`/`ref`/`mut`/`^mut`/`new`/`via`/`derive`), `type`/`type nom`/`type sum`/`linear`, `sub`/`pkg` representation visibility, `recur` + termination proofs, static refinements and `where` proofs, `eff fn` direct handlers, abort-only (`-> never`) and strictly tail-resumptive `@ctl` handlers (e.g. `AsyncIo::host`), non-escaping closures (including `&up(mut)`), escaping pure/read-only closures, `meta` evaluation, `defer`, `Parallel::join` (outside thread-local `Sys::Arena` within the 512-byte flat `sret` cap), and `Sys::Atomic` (including zero-allocation `.bss` `Sys::Atomic::static_cell`).

| Boundary | Default (GC) | `@no(gc)` (`@alloc`) | `@no(gc, alloc)` / `--freestanding` |
| :--- | :--- | :--- | :--- |
| **Collections & strings** | GC `[]T`, `[K: V]`, `Set<T>`, `str`, `bytes` | Linear `Sys::Buffer<T>`, fixed `[N]T`, `Sys::Arena` (`fixed`/`frame`/`scoped`), static `str`/`bytes` literals | Fixed `[N]T` (flat ≤ 512 B), caller-provided `Sys::Buffer<T>` / `Sys::Arena::fixed`, static literals |
| **Integer bounds (`int`)** | Arbitrary-precision `BigInt` fallback on overflow | Must statically prove 64-bit fit (`I64` or `U64`) or use `Bits` (`E0628`) | Same 64-bit proof (lowered to 8/16/32-bit C registers on 32-bit `--freestanding`) |
| **Closures & composites** | Any closure, cyclic graphs, arbitrary-size structs | Non-escaping closures (incl. `&up(mut)`), escaping pure/read-only closures, flat composites ≤ 512 B (no escaping mutable closures, `E0628`) | Same as `@no(gc)` (stack/value-only) |
| **Effects & `@ctl`** | Direct `eff fn`, arbitrary stackful `@ctl` (incl. `Task` M:N fibers) | Direct `eff fn`, abort-only `@ctl -> never`, strictly tail-resumptive `@ctl` (e.g. `AsyncIo::host`; stackful suspension fails `E0628`) | Same as `@no(gc)` |
| **Sync & concurrency** | `Sync::SharedCell`, `Sync::Mutex`, `Sync::Channel`, `Task`, `Parallel::join`, `AsyncIo`, `Sys::Atomic` | `Sync::Mutex`, `Sync::Channel`, `Parallel::join` (flat ≤ 512 B, outside `Sys::Arena`), `AsyncIo`, `Sys::Atomic` (no `Sync::SharedCell` / `Task`) | `Sys::Atomic::{scoped, static_cell}`, `Sys::Mmio`, `Sys::Static`, `AsyncIo` |

Because pure helpers share one language, narrow range refinements (`U16`, `U32`) or `Bits` (`std/bits`) let the exact same logic run cleanly in both GC and `@no(gc)` callers without duplicating functions or inserting dummy runtime caps:

```ril
sub SharedMath {
    @no(gc)
    use std/bits

    pub type Point = .{ x: U32, y: U32 }

    -- Narrow input refinements prove `base + x` fits `U32` with zero runtime branches.
    pub fn make_adder(base: U16) -> fn(U16) @no(gc) -> U32 {
        \x -> base + x
    }

    -- `derive` works identically on flat composites under `@no(gc)`.
    pub fn shift_x(base: Point, dx: U32) -> Point {
        derive base {
            base.x = Bits::wrapping_add_u32(base.x, dx)
        }
    }
}

-- Default GC caller: freely builds GC arrays using the `@no(gc)` helpers above.
fn gc_caller() -> new []int {
    let add10 = SharedMath::make_adder(10)
    let p = SharedMath::shift_x(.{ x: add10(5), y: 2 }, 7)
    [p.x, p.y]
}

-- `@no(gc)` caller: combines `derive`, abort-only `@ctl`, linear `Sys::Buffer`, and `defer`.
sub Kernel {
    @no(gc)
    use std/sys

    eff Bail {
        fn fail(code: U8) @ctl -> never
    }

    pub fn run_sys() @io -> () {
        let add10 = Super::SharedMath::make_adder(10)
        let moved = Super::SharedMath::shift_x(.{ x: add10(5), y: 2 }, 7)

        let code = {
            with @ctl Bail::fail = \c -> c
            let Ok(mut buf) = Sys::Buffer::alloc<U8>(16, 0) else {
                Bail::fail(12)
            }
            defer Sys::Buffer::free(buf)
            if moved.x > 20 {
                Bail::fail(1)
            }
            match Sys::Format::write_u32(mut buf, moved.x) {
                Ok(n) -> match Sys::Io::write_stdout(ref buf, 0, n) {
                    Ok(_) -> ()
                    Err(_) -> ()
                }
                Err(_) -> ()
            }
            0
        }
        let _ = code
    }
}
```

### Structured parallelism and synchronization (`Parallel`, `Sync`)

Scoped contiguous views (`ref []T` and fixed-length `mut [n]T`) accept arrays, `bytes`, and scalar `Sys::Buffer<T>` directly with zero heap allocation. Combine `Array::split_mut` (or `Sys::Buffer::split_mut` for `Sys::Buffer<T>` including AoS flat-record buffers) and `Parallel::join` for race-free fork-join parallelism without lifetimes, and use `Sys::Atomic`, `Sync::Mutex` (`@no(ctl, block, panic)`), and `Sync::Channel::create` for portable cross-thread coordination across GC and `@no(gc)`:

```ril
use std/parallel
use std/sync

mut fn par_scale(mut xs: [n]int, factor: int) @no(ctl, block) -> () {
    let m = len(ref xs)
    if m <= 16 {
        recur in(0..m) as i {
            xs[i] *= factor
        }
    } else {
        let mid = m / 2
        Array::split_mut(mut xs, mid, \mut left, mut right -> {
            let _ = Parallel::join(
                \-> par_scale(mut left, factor),
                \-> par_scale(mut right, factor),
            )
            ()
        })
    }
}

type Counter = .{ var total: int }

fn parallel_demo() @io -> int {
    with Sync::host()
    let mut xs = [1, 2, 3, 4]
    par_scale(mut xs, 2)
    let res = Sync::Mutex::scoped(Counter.{ var total: 0 }, \ref m -> {
        let _ = Parallel::join(
            \-> Sync::Mutex::lock(ref m, \mut c -> { c.total += 10 }),
            \-> Sync::Mutex::lock(ref m, \mut c -> { c.total += 20 }),
        )
        Sync::Mutex::get(ref m).total
    })
    let mtotal = Result::value_or(res, 0)
    xs[0] + mtotal
}
```

### Structured concurrency, `SharedCell`, and zero-copy `AsyncIo`

Use `std/task` (`Task::{scope, spawn, await, join, race, yield_now, blocking, host, sim}`) for M:N fiber concurrency with deterministic LIFO `defer` cancellation, `Sync::SharedCell` (`@gc`) for lock-free RCU snapshot updates via `derive`, and `std/async_io` (`linear AsyncIo::Operation`) for zero-copy async I/O compatible with `@no(gc, alloc)`:

```ril
use std/sync
use std/task
use std/time

type Stats = .{ var hits: int }

fn simulated_race_demo() -> int {
    Task::sim(2026, 0, \-> {
        let stats = Sync::SharedCell::create(Stats.{ var hits: 0 })
        let winner = Task::race(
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
            Task::Winner::Second(v) -> v
            Task::Winner::First(v) -> v
        }
        out + Sync::SharedCell::load(stats).hits
    })
}
```

---

## 5. Standard library map (35 modules)

Design and naming rules for the standard library are specified in [STD_GUIDELINES.md](STD_GUIDELINES.md).

- **Layer 0 (zero imports)**: `core` (erased `Len`/`Pre`/`IsTag`/`All`, `Option`, `Result`, `Ordering`, `Panic`, `AllocError`, `Buffer`, `Set`, `StaticInit`, `U8`–`U64`/`I8`–`I64`, `@Sync`), `ctl` (`Ctl::Signature`, `Ctl<F |> Signature>`, `Ctl::resume`, `Ctl::unwind`), `platform` (`TARGET`, `OS`, `ARCH`, `ENDIAN`, `POINTER_WIDTH`, `IS_*`, `HAS_*`).
- **Prelude-reexported (13 modules → `prelude`)**: `core`, `ctl`, `meta`, `array`, `bytes`, `float`, `int`, `map`, `math`, `option`, `result`, `set`, `string` (plus `clone`).
- **Opt-in collections & data structures**: `deque` (`Deque<T>`), `heap` (`Heap<T>`).
- **Low-level, systems, FFI & concurrency**: `bits`, `endian`, `ffi` (`Error`, `Fault`, `Handle`, `OwnedHandle`, `Symbol`, `@Ffi::Async`), `sys` (`Buffer`, `Arena`, `Atomic`, `Mmio`, `Static`, `Interrupt`, `Layout`, `Format`, `Io`, `Mmap`), `parallel` (`join`, `available_parallelism`), `sync` (`Mutex`, `Channel`, `SharedCell`), `task` (M:N fibers + `Task::sim`), `async_io` (zero-copy `Operation` + `AsyncIo::sim`).
- **Host/capability modules & testing** (structured `Error` enums + `message`, bridged to `@io` via `host` or deterministic simulators): `io` (`capture`), `time` (`Duration`, `Clock`, `SystemClock`, `sim`, `sleep_budget`), `env` (`FakeConfig`, `temp_dir`, `home_dir`, `executable_path`), `path`, `fs` (`memory`, `TempDir`), `net` (`sim`), `process` (`Child`, `Signal`), `random` (`Entropy`, `host`, `seeded`, `fill`), `os`, `test` (`Case`, `assert`, `assert_eq`, `tag`).

Query exact public signatures and memory tiers (`no_alloc` / `alloc` / `poly` / `gc`) from the CLI, orchestrate multi-target workspaces (`[workspace]` in `ril.toml`), and prepare native cross-compilation runtimes:

```sh
ril inspect std --no gc --pretty
ril inspect std/sys --pretty
ril check --workspace && ril test --workspace && ril build --workspace
ril target check-rt --triple aarch64-unknown-linux-musl
ril target build-rt --triple aarch64-unknown-linux-musl --out-dir dist/rt
```

Across JS (`js/node`, `js/browser`) and Python (`py`) FFI boundaries, scalar `Sys::Buffer<T>` parameters pass zero-copy as `TypedArray` / `memoryview` views with automatic post-call detachment or release on exit and unwind.
