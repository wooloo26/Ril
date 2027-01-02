# Ril Guide and Paradigms

A concise, code-first guide to Ril's mental model, core syntax, state paradigms, and `@no(gc)` systems model. See [std/README.md](../std/README.md) and [pkgs/README.md](../pkgs/README.md) for library conventions, `ril doc std` for live standard-library APIs, and `ril --help` (`ril help manifest`, `ril help targets`) for CLI, `ril.toml`, and target reference.

---

## 1. Mental model (Ril vs. Rust)

Ril uses familiar keywords (`let`, `mut`, `ref`, `match`, `per`, `loop`) with **different semantics** from Rust. Do not project ownership, borrowing, lifetimes, moves, or `Drop` onto Ril:

| Rust concept | Ril reality |
| :--- | :--- |
| Ownership & lifetimes (`'a`) | **No memory ownership or lifetimes.** Access modes govern static read/write authority, not memory lifetime. |
| `&T` / `&mut T` reference types | `ref`, `mut`, `^mut` are **access modes** (no `*x`, no pointer types). Declarations prefix `ref fn` / `mut fn` / `^mut fn`; `&up`/`&env`/`&no(up)`/`&detach`/`&..`/`@&` are state clauses; `-> new(...)`/`ref(...)`/`^mut(...)`/`via(...)` express return provenance. |
| Move semantics | Plain `let y = x` shares a deeply immutable snapshot without invalidating `x`. `new` marks unbound newly constructed `Writable` values (plus scope-exit promotion of `let mut` locals and single-capturer closures). |
| Affine `Drop` destructors | Reclamation never runs user code (under GC or `@no(gc)`). Deterministic cleanup uses LIFO `defer` paired with must-consume `linear` types (`linear type nom` / `linear type sum`, `E0625`). |
| `for` / `while` / `loop` | 3-pillar structured loops: `per` for terminating iteration & folds (`onward` / `leave`), `loop` + tight `recur(...)` + `leave` for general state/cursor/dual-endpoint loops (termination-checked unless `loop @diverge`), and `return recur target(...)` for constant-stack tail jumps. |
| `struct` / `enum` / `trait` | Unified `type` family: aliases & erased `type fn` (incl. `-> type nom \| sum` and `<sum { ... }>`), nominal wrappers (`type nom`, wrapped with `T::(...)` and always unwrapped explicitly with `._`), algebraic & GADT sums (`type sum`), and orthogonal `sub`/`pkg` visibility. |
| Exceptions / `async` coloring | One-shot algebraic effects (`eff`, `@ctl`, `Ctl<fn(...) -> ...>`, `with`, `with fn`, `@with(...)`) without function coloring; fallible `!<T, E>` values must be inspected (`E0720`). |
| GC vs. manual memory | **Uncolored mixing**: GC by default; `@no(gc)` / `@no(alloc)` opt out per function, `sub`, file, or `ril.toml` in the same language. |

---

## 2. Core syntax cheat sheet

### Access modes, `new`, `via`, nominal `._`, and `derive`

- `let` pins a slot; `var` allows slot reassignment (must be reassigned). Plain bindings hold deeply immutable snapshots.
- `ref` reads live values (`ref fn`, `-> ref(x) T` attenuating on immutable inputs); `mut` grants exclusive writes (`mut fn`, call-site `mut`); `^mut` marks retained shared writers (`^mut fn`, `-> new(^mut x)`).
- `via` binds a static mode template (`-> via(x) T`). `-> new` appears only on `Writable` return types; `!Writable` records/nominals are deeply immutable by default. `&env` marks functions escaping a live closure environment.
- Nominal types (`type nom`) wrap via tight `T::(...)` and **always** project payload via explicit `._` (`x._`, `x._.field`, `T._.field`). `type(sub)`/`type(pkg)` seals the whole representation; per-field `sub`/`pkg` on a transparent nominal record seals individual fields while leaving transparent fields readable via `x._.field`. `sub` blocks isolate scope: import inside the `sub` or qualify parent items with `Super::`.
- `derive` applies confined copy-on-write edits to an immutable snapshot, returning an immutable snapshot `T` (not `new T`) while leaving the original intact and re-verifying invariants on exit. Unhandled `@ctl` effects are prohibited inside `derive` (`E0616`).

```ril
type Box = .{ var n: int }

sub Handle {
    pub linear type(sub) nom Fd(.{ raw: int })
    pub fn open(raw: int) -> Fd { Fd::(.{ raw }) }
    pub ref fn id(ref fd: Fd) -> int { fd._.raw }
    pub fn close(fd: Fd) -> () { let Fd::(.{ raw: _ }) = fd }
}

fn first_elem<T>(via xs: []T |> NonEmpty) -> via(xs) T { xs[0] }
mut fn bump(mut b: Box, delta: int) -> () { b.n += delta }

fn core_demo() -> (int, int, int) {
    let snap = Box.{ var n: 10 }
    let next = snap |> derive(d) { d.n += 5 }
    let mut live = Box.{ var n: 1 }
    bump(mut live, 2)
    let arr = [Box.{ var n: 3 }]
    let ref head = first_elem(ref arr)
    let fd = Handle::open(7)
    defer Handle::close(fd)
    (snap.n + next.n, live.n + head.n, Handle::id(ref fd))
}
```

### Propagation and optional access

Use `^` to return early from the current function or closure on `None` or `Err`. Safe access keeps an optional value in the expression. In a pipeline the marker goes after any access mode and applies to that step's result.

```ril
type Label = .{ name: str }
fn name_or(x: ?Label) -> str { x?.name ?? "guest" }
fn require_name(x: ?Label) -> ?str { Some((^x).name) }
fn positive(n: int) -> !<int, str> { if n > 0 { Ok(n) } else { Err("nonpositive") } }
fn increment(n: int) -> !<int, str> {
    let value = n |> ^positive
    Ok(value + 1)
}
```

An unconditional `defer close(h)` consumes `h` on scope exit. Use `defer? close(h)` or `defer? h |> close` if another path can return or consume the resource. For a cleanup block, name the existing binding explicitly, as in `defer? handle { close(handle) }`. The compiler infers the resource for a direct or piped call and disarms the entire action on transfer. Both forms participate in the same LIFO cleanup order.

### Templates and static computation

Use `quote fn` to describe generated code and `meta fn` for the computations that build it. Write `macro(name(arguments))` at the expansion site. A strict parameter binds a value once. A `meta` parameter must be known during expansion. A `quote<T>` parameter carries an expression for the template to place where needed.

```ril
quote fn when(enabled: bool, action: quote<()>) -> () {
    if enabled { quote[action] }
}

fn read(enabled: bool) -> int {
    macro(when(!enabled, quote { return 0 }))
    42
}
```

The caller supplies the `return`, so it still exits `read`. A template can introduce a loop with its own control transfers. It cannot redirect a caller's jump to that loop.

Construct expressions with `quote(expr)` and blocks or sequences with `quote { ... }`. Insert an existing fragment or identifier with `quote[part]`; ordinary static values (`int`, `str`, `bool`) lift directly inside `quote { ... }` without `quote[...]`. Call `meta fn` from runtime code with `meta(...)`, branch on static types with `meta match <T>`, and match any sum variant payload arity with `Tag(..)`. The generated program decides which paths run and how often. Its linear resources follow the same rules as in handwritten code. Use `Macro::each` from `std/macro` to generate complete match arms or sum members.

For a short call, use `macro(...)`. When the expansion needs intermediate names, use `macro { ... }`. The `let` bindings are static and local to this expansion. Here each tag contributes one complete member to `Event`.

```ril
use std/macro

type sum State { Idle; Running(int) }
type sum Event {
    macro {
        let tags = Meta::sum_tags(<State>)
        tags |> Macro::each(\tag -> quote {
            quote[Macro::identifier(tag)]
        })
    }
}

let _: Event = Event::Running
```

The last expression can also be a fragment. In `macro { let part = quote(20 + 1); quote { quote[part] * 2 } }`, only the final expression supplies code to the caller.

A planner receives bound inputs and separating words in source order. In `{x} plus {y} plus {z}`, the three inputs and two words take five positions in `view.nodes`. Use ordinary array operations to parse them. For a complete sequence of consecutive inputs, `Macro::input_run(view.nodes)` returns the slot range and optional separator. The planner decides what `plus` means.

### Bit layouts and integer operations

Read a layout from high to low. The first example takes three bytes and produces four six-bit values, as used by Base64. The second example uses `int:` to select arbitrary precision, so the right shift preserves the sign.

```ril
macro(bits) fn sextets(first: U8, second: U8, third: U8) -> (0..64, 0..64, 0..64, 0..64) {
    first | second | third -> 6 | 6 | 6 | 6
}
fn halve_by_power(value: int, count: Nat) -> int {
    macro(bits { int: {value} shift_right {count} })
}
```

Use `{expression}` for a strict Ril input. A field can carry a `:width` to prove it fits and a `[low..high]` slice to select bits. Bit zero is least significant.

Write `and`, `or`, `xor`, `shift_left` and `shift_right` between operands. Only `not` comes before its operand. A chain can repeat `and`, `or` or `xor`. Group different operations or successive shifts with parentheses.

```ril
macro(bits) fn combine(a: U32, b: U32, mask: U32) -> U32 {
    (a xor b) and mask
}
macro(bits) fn extract(value: int, offset: Nat) -> int {
    int: (value shift_right offset) and 255
}
let _: bool = macro(bits { int: 1 or 2 or 4 }) == 7
```

### Structured loops (`per`, `loop`, `recur`, `leave`, `onward`), phases, and proofs

- `per [ref | via] source [as pat] [, init as acc] [where ...] { ... } [else { ... }]` always terminates over ranges, arrays, `bytes`, maps, and sets (`[per ... -> elem]` / `[per ... -> k: v]` for comprehensions; `meta per` for compile-time unrolling). 0-state `per` steps via `onward` / fallthrough and exits via `leave [val]` + optional `else`; 1-state `per` folds via `onward next` / tail expression and returns the final state.
- `loop [@diverge] [inits] [where ...] { ... } [else { ... }]` drives stateful, single-cursor (`a..b as i`), or auto-guarded dual-endpoint (`a..b as lo..hi`) loops with tight `recur(...)` and `leave [val]`, proving termination automatically unless `loop @diverge`.
- `return recur target(args...)` guarantees constant-stack tail jumps for self-recursion, `where` siblings, and same-module top-level functions (clearing `@abort` on pure tail-jump cycles).
- `in(x, target)` is a pure membership predicate (ranges, maps, sets, `meta` type sets, and static `|>` refinements).
- Generic values use `F<n>` for a name and `F<{ n + 1 }>` for a computation. A static block can also produce a type or pass a predicate such as `All<{\n: int -> n < limit}>`, where `limit` is an enclosing `meta` parameter. Array types like `[n + 1]int` keep their normal syntax.
- When two complete readings are possible, group the generic function as in `outer((f<T, U>)(x))`, or group the comparison as in `outer((a < b), c > (d))`. After a generic list, a second `>` begins the comparison in `Len<values> > index`. The compact spelling `Len<values>>index` has the same meaning.
- Use `fn` for runtime work, `meta fn` and `meta let` for static computation, `type` and `type fn` for erased proofs and type constructors, and `quote fn` for templates. Static callbacks use ordinary function types such as `fn(str) -> Macro::Variants`.

```ril
fn binary_search(xs: [n]int, target: int) -> ?(0..n) {
    loop 0..len(xs) as lo..hi {
        let mid = lo + (hi - lo) / 2
        match {
            xs[mid] == target -> leave Some(mid)
            xs[mid] < target  -> recur(lo: mid + 1)
            _                 -> recur(hi: mid)
        }
    } else {
        None
    }
}

fn sum_positive(xs: []int) -> int {
    per xs as x, 0 as acc {
        if x <= 0 { onward acc }
        acc + x
    }
}

fn proof_demo(xs: []int, i: int) -> int {
    let checked = if in(i, 0..len(xs)) { xs[i] } else { xs?[i] ?? 0 }
    let idx = binary_search([1, 4, 9], 4) ?? 0
    checked + idx + sum_positive(xs)
}
```

**Proof idioms vs. anti-patterns**: On `E0323`/`E0362`/`E0628`, either (1) tighten parameter refinements/`where` contracts on internal helpers, (2) return `?T` / `!<T, E>` at untrusted boundaries (`xs?[i]`), or (3) use explicit wrapping/saturating `Bits` (`std/bits`) or `Int::clamp`. Never silence proofs with dummy fallback branches (`if i < len(xs) { xs[i] } else { 0 }`) or arbitrary magic caps.

### Effects (`eff`, `with`, `with fn`, `@ctl`, `@no(...)`)

- `eff` declares direct `fn` ops and one-shot `@ctl` ops; `@io` is the sole built-in system effect.
- `with Eff::op = expr` / `with { ... }` / `with Io::host()` are block-scoped statements. Resumable `@ctl` handlers receive linear `k: Ctl<fn(...) -> R>`, discharged once via `Ctl::resume` or `Ctl::unwind`. Abort-only `@ctl -> never` handlers cannot resume and omit `k` (e.g. `with @ctl Abort::fail = \msg -> Err(msg)`).
- The compiler infers `gc`, `alloc`, `ctl`, `block`, `panic`, `abort` and `diverge` across calls. Use the prelude aliases `Effect::Managed` (`gc + ctl + panic`) and `Effect::Suspend` (`ctl + block`) to restrict behavior.
- A single `@no(...)` at the start of a file or `sub` after its imports covers runtime functions and foreign declarations in that scope and nested scopes.

```ril
eff Emit { fn send(v: int) @ctl -> () }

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

sub Arithmetic {
    @no(Effect::Managed)

    pub fn add(a: U32, b: U32) -> int { a + b }
    pub fn twice(a: U32) -> int { add(a, a) }
}
```

---

## 3. Four state paradigms

| Paradigm | State shape | When to prefer |
| :--- | :--- | :--- |
| **1. Explicit context** | Record or `type(sub) nom` | Default choice: direct `mut`/`ref`, zero closures, zero `^mut` |
| **2. Encapsulated closures (`where`)** | Private local state | Object-style capability record of `ref`/`mut`/`^mut` callable fields |
| **3. Immutable + `derive`** | Immutable snapshots | Checkpoints, functional updates, lock-free `Sync::SharedCell` |
| **4. Effect-scoped (`eff` + `with`)** | Handler-owned state | Ambient context across deep call trees or higher-order callbacks |

```ril
-- 1. Explicit context passing (default)
sub Ledger {
    pub type(sub) nom State(.{ var total: int, mut entries: []int })
    pub fn create() -> new State { State::(.{ var total: 0, mut entries: [] }) }
    pub mut fn record(mut s: State, delta: int) -> () {
        s._.total += delta
        Array::push(mut s._.entries, delta)
    }
    pub ref fn total(ref s: State) -> int { s._.total }
}

-- 2. Encapsulated closures (`where`)
type CounterHandle = .{
    ^mut bump: fn(delta: int) &up -> (),
    ref read: fn() &up(ref) -> int,
}

fn new_counter() &env -> new CounterHandle {
    let mut st = State.{ var n: 0 }
    CounterHandle.{ ^mut bump: inc, ref read: \-> st.n }
where
    type State = .{ var n: int }
    mut fn inc(delta: int) &up(mut st) -> () { st.n += delta }
}

-- 3. Immutable + `derive`  &  4. Effect-scoped state
eff Audit { fn record(delta: int) -> () }

fn paradigms_demo(deltas: []int) -> int {
    let mut led = Ledger::create()
    let mut ctr = new_counter()
    let mut seen: []int = []
    {
        with Audit::record = \d -> Array::push(mut seen, d)
        per deltas as d {
            Ledger::record(mut led, d)
            ctr.bump(d)
            Audit::record(d)
        }
    }
    Ledger::total(ref led) + ctr.read() + len(ref seen)
}
```

---

## 4. Systems, `@no(gc)`, and concurrency

Ordinary GC code and `@no(gc)` / `@no(alloc)` code share one language without function coloring (all access modes, `type`/`nom`/`sum`/`linear`, `per`/`loop`/`recur`, refinements, direct `eff fn`, abort-only & tail-resumptive `@ctl`, non-escaping closures, `meta`, `defer`, `Parallel::join`, and `Sys::Atomic` work identically). Only five boundaries differ:

| Boundary | Default (GC) | `@no(gc)` (`@alloc`) | `@no(gc, alloc)` / `--freestanding` |
| :--- | :--- | :--- | :--- |
| **Collections & text** | GC `[]T`, `[K: V]`, `Set<T>`, `str`, `bytes` | Linear `Sys::Buffer<T>` (supports `buf[i]` and coerces to `ref []T`/`mut [n]T` preserving `LenEquals`), fixed `[N]T`, `Sys::Arena`, static literals | Fixed `[N]T` (flat ≤ 512 B), caller `Sys::Buffer`/`Sys::Arena::fixed`, static literals |
| **Integer bounds (`int`)** | Arbitrary-precision `BigInt` fallback | Static 64-bit fit proof (`I64`/`U64`) or `Bits` (`E0628`) | Same 64-bit proof (narrow C registers on 32-bit `--freestanding`) |
| **Closures & composites** | Any closure or cyclic graph | Non-escaping closures, escaping pure/read-only closures, flat composites ≤ 512 B | Stack/value-only |
| **Effects & `@ctl`** | Direct `eff fn`, stackful `@ctl` (`Task` fibers) | Direct `eff fn`, abort-only `@ctl -> never`, tail-resumptive `@ctl` (`AsyncIo::host`) | Same as `@no(gc)` |
| **Concurrency** | `Sync::SharedCell`, `Mutex`, `Channel`, `Task`, `Parallel::join`, `AsyncIo`, `Sys::Atomic` | `Sync::Mutex`, `Channel`, `Parallel::join`, `AsyncIo`, `Sys::Atomic` | `Sys::Atomic::{scoped, static_cell}`, `Sys::Mmio`, `Sys::Static`, `Parallel::join`, `AsyncIo` |

Pass one structure of zero-argument functions to either join. Use `Parallel::join((f, g, h))` for positions, `.{ user: f, count: g } |> Task::join` for names, or `jobs |> Parallel::join` for an array. Each branch keeps one result slot, even if it returns a tuple. Initializers run once in source order. Records use field-name order for scheduling and observing failures.

Choose `Parallel::join` for nonblocking work with disjoint writes. All siblings finish before a panic propagates. Choose `Task::join` for work that can suspend. All jobs start in one scope before the first wait, and observing a panic cancels unfinished siblings. Both return `Err` in its original slot for the caller to inspect.

```ril
use std/parallel
use std/sync
use std/task
use std/time

fn joined_values() -> (int, bool, str) {
    let ((n, ok), label, increment) = (\-> (40, true), \-> "Ril", \-> 2) |> Parallel::join
    (n + increment, ok, label)
}

mut fn par_scale(mut xs: [n]int, factor: int) @no(Effect::Suspend) -> () {
    let m = len(ref xs)
    if m <= 16 {
        per 0..m as i { xs[i] *= factor }
    } else {
        Array::split_mut(mut xs, m / 2, \mut left, mut right -> {
            let _ = Parallel::join((
                \-> par_scale(mut left, factor),
                \-> par_scale(mut right, factor),
            ))
            ()
        })
    }
}

fn read_pair() -> (str, int) {
    Task::simulate(42, 0, \-> {
        let result = .{
            title: \-> { Time::sleep_ms(30); "Ril" },
            count: \-> { Time::sleep_ms(10); 3 },
        } |> Task::join
        (result.title, result.count)
    })
}

fn concurrency_demo() -> int {
    let mut xs = [1, 2, 3, 4]
    par_scale(mut xs, 2)
    let race_val = Task::simulate(2026, 0, \-> {
        match Task::race(\-> { Time::sleep_ms(200); 1 }, \-> { Time::sleep_ms(50); 42 }) {
            Task::Winner::First(v) | Task::Winner::Second(v) -> v
        }
    })
    xs[0] + race_val
}
```

---

## 5. Fast stdlib lookup & workflow

The embedded modules follow the [library design rules](../std/README.md). Query live APIs directly from the toolchain rather than memorizing module lists:

```sh
ril doc std                              # overview of all stdlib modules
ril doc std/prelude --expand             # all names always in scope
ril doc std/array --signatures-only      # compact public signatures
ril doc std --search split               # search across all stdlib modules
ril doc std/sys --no gc                  # filter @no(gc)-compatible APIs
ril check --with-lint .                  # batched compile + lint + fix hints
ril fix .                                # auto-fix safe issues & print remaining errors
```
