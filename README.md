# Ril

A language made for my eyes to read and AI to write.

I designed Ril partly to keep AI-written code in check, and partly for my own taste. I want reading and reviewing code to feel good. It is not just a mashup of ideas I like; it also deliberately strips away language traditions I dislike, all around a single rule: data access should always be traceable. Even GC and manual memory management can live in the same program, clearly separated at the boundary and still easy on the eyes.

It cares about the big things and cuts out the noise. There are no lifetimes, borrow-checker gymnastics, pointer syntax, hidden destructors, class hierarchies, trait boilerplate, or async/sync function coloring to wrestle with. Instead, the compiler stops mutation, aliasing, side effects, errors, and infinite loops from quietly spreading across functions. Everything shows up right where you are reading. If a design gets messy, the signatures start looking ugly on their own, so you notice right away.

Access modes, refinements, and static proofs are all erased at compile time, so all of this does not have to be slow:

| Mode | Runtime vs C / Rust |
| :--- | :--- |
| `@no(gc)` (native / C11) | ~1x to 2x |
| GC (native) | ~1x to 5x |

## 26 keywords

Throwing this many ideas into one language only works if the syntax stays small. Ril has 26 reserved keywords and folds related concepts cleanly without blurring distinct ones:

- `type` unifies every type declaration (`type A = B` aliases, `type fn` erased type functions including generative `-> type nom` / `-> type sum` mapped sums, `type nom` nominal wrappers, and `type sum` algebraic & type-indexed GADT sums); `meta[...]` attaches metadata and `ffi(...)` declares foreign boundary namespaces. No `class`, `trait`, or macro language.
- `recur` handles every loop and constant-stack tail jump (`return recur target(...)` across `where` siblings or self-recursion), making terminating loops and `@no(abort)` state machines natural to write. No `for`, `while`, `loop`, `break`, or `continue`.
- `eff` and `with` handle dependency injection, local state, and resumable control flow. No hidden exceptions or colored functions.
- `meta` and `<T>` handle compile-time code and type reflection in normal Ril syntax. No macros and no separate type-level language.

## Mutation, aliasing, and `derive`

Deep immutability is the default: plain `let` values and types with no `var`, `mut`, or `^mut` fields stay immutable automatically, with no extra keywords or annotations. To update an immutable value, `derive` lets you write normal local edits on a draft instead of nested spreads, leaving the original untouched and re-checking invariants on exit. Function headers carry a 4-level access prefix (`fn`, `ref fn`, `mut fn`, `^mut fn`), and live arguments mark `ref`, `mut`, or `^mut` at the call site too (while immutable values pass bare), so you can tell what only reads and what writes without jumping to another file.

Shared mutation and stateful closures are still allowed, but they are loud on purpose. When a function keeps a shared mutable reference or returns a closure over live state, `^mut fn`, `-> new(^mut ...)`, and `&env` show up right in the signature so the coupling stands out during review.

```ril
type Counter = .{ var n: int }

-- Plain `fn` stays pure; `new` marks a freshly created writable value
fn fresh(n: int) -> new Counter {
    Counter.{ var n }
}

-- Function prefixes (`ref fn`, `mut fn`, `^mut fn`) announce the access role up front
mut fn add_from(mut dst: Counter, ref src: Counter) -> () {
    dst.n += src.n
}

-- Shared mutable aliasing is allowed, but `^mut` stays visible from header to return type
^mut fn share(^mut c: Counter) -> new(^mut c) [^mut; 1]Counter {
    [^mut c]
}

pub fn demo() -> (int, int, int) {
    let frozen = fresh(1)
    let next = frozen |> derive(draft) { draft.n += 1 } -- `frozen.n` is still 1

    let mut a = fresh(2)
    let mut b = fresh(3)
    add_from(mut b, next) -- immutable `next` passes bare; `mut` marks writes (b.n == 5)
    add_from(mut a, ref b) -- live `b` requires `ref` at the call site (a.n == 7)

    let mut alias = share(^mut a) -- `^mut` stays visible wherever shared mutation goes
    alias[0].n += 10 -- a.n == 17
    -- add_from(mut a, ref alias[0]) -- compile error: `alias[0]` aliases `a`

    (frozen.n, next.n, a.n) -- (1, 2, 17)
}
```

## Effects and `with`

Functions cannot quietly do I/O, touch ambient state, or jump out of control flow. Every effect goes in the signature, and the compiler requires the list to be exact (nothing missing, nothing left over). In real Ril code, host capabilities are split finely (like `@Fs::Read` or `@Io::Console`), so you can see at a glance that a function only reads files, and swap in an in-memory handler like `with Fs::memory()` in tests without mocks. If a function grows too many `@` tags, you can tell right away it is doing too much.

```ril
eff Clock {
    fn now_ms() -> int
}

eff Audit {
    fn log(msg: str) -> ()
}

-- If it isn't in the signature, the function can't do it
fn charge(amount: int) @Clock @Audit -> int {
    let ts = Clock::now_ms()
    Audit::log("ts={ts} amount={amount}")
    amount
}

pub fn run_charge() -> (int, []str) {
    let mut logs: []str = []
    let paid = {
        with {
            Clock::now_ms = \-> 1700
            Audit::log = \msg -> Array::push(mut logs, msg)
        }
        charge(50)
    }
    (paid, logs)
}
```

## Cleanup and errors

Nothing runs a hidden destructor when a scope ends. Resources that must be closed are marked `linear type nom` (or `linear type sum`), so the compiler will not let you forget them, and `defer` puts the cleanup right next to where the resource is opened. Fallible results (`!<T, E>`) cannot be ignored either.

```ril
sub File {
    pub linear type(sub) nom Handle(.{ id: int })

    pub fn open(id: int) -> Handle { Handle::(.{ id }) }
    pub ref fn read_size(ref h: Handle) -> int { h._.id * 64 }
    pub fn close(h: Handle) -> () { let Handle::(.{ id: _ }) = h }
}

pub fn inspect_file(id: int) -> !<int, str> {
    if id <= 0 {
        Err("invalid id")
    } else {
        let h = File::open(id)
        defer File::close(h) -- guaranteed to run, right where you can see it
        Ok(File::read_size(ref h))
    }
}
```

## Refinements, proofs, and loops

Value rules live in types (`|>`) and are proved at compile time with zero runtime cost. You write custom refinement predicates as erased `type fn`s and state preconditions, postconditions, or loop invariants with `where`, and the built-in solver checks them without tactic scripts. Indexing `xs[i]` requires a static bounds proof (unchecked indexing uses `xs?[i]` and returns `?T`), so off-by-one bugs get caught before running anything. Loops (`recur`) are built so terminating loops come naturally, and the compiler checks termination by default. If a loop is meant to run forever, you have to write `recur @diverge`.

```ril
pub type Span = .{ lo: int, hi: int }
pub type fn ValidSpan<s: Span> -> bool { s.lo < s.hi }

-- Custom refinement predicates and preconditions are plain `type fn` and `where` expressions
pub fn make_span(lo: int, hi: int) -> Span |> ValidSpan where lo < hi {
    Span.{ lo, hi }
}

-- A loop invariant in `where` proves the returned array has exact length `n`
pub fn build_range(n: Nat) -> new [n]int {
    let mut out: []int = []
    recur 0..n as i
    where Len<out> == i {
        Array::push(mut out, i)
        recur(i + 1)
    }
    out
}

-- `n` is proved to stay in bounds, so `xs[i]` needs no runtime check
pub fn sum_prefix(xs: []int, n: 0..=Len<xs>) -> int {
    recur 0..n as i, 0 as acc {
        recur(i + 1, acc + xs[i])
    } else {
        acc
    }
}
```

## Type-level and `meta` programming

There are no macros, no trait boilerplate, and no separate language for type gymnastics. `meta fn` and `type fn` share one compile-time layer: `meta fn` computes compile-time values (constants, field lists, static checks), and `type fn` computes erased types, constraints, and associated types in the same Ril syntax, calling `meta fn` directly. Even integer widths like `U8` are plain `type` definitions, and runtime code enters this layer with `meta` expressions or `meta match <T>`.

```ril
-- Integer widths are plain range types (`std/core` defines `pub type U8 = 0..=255` this way)
pub type U24 = 0..=0xFFFFFF

-- `meta fn` runs normal Ril at compile time
pub meta fn has_field(fields: []Meta::Field, name: str) -> bool {
    recur in(fields) as f {
        if f.key == name {
            return true
        }
    }
    false
}

-- `type fn` calls `meta fn` directly for zero-cost constraints and associated types
pub type fn HasId<T: .{ .. }> -> bool {
    has_field(Meta::fields(<T>), "id")
}

pub type fn ContainerKey<C> -> type {
    match <C> {
        <[let Key: _]> -> <Key>
        <Set<let Elem>> -> <Elem>
        _ -> Meta::compile_error("expected a map or Set")
    }
}

-- Runtime code enters the same static layer with `meta match <T>`
pub fn describe<T>(x: T) -> str {
    meta match <T> {
        <int> -> "int:{x}"
        _ -> String::repr(x)
    }
}
```

## Targets

Ril compiles to native binaries via Cranelift (JIT/AOT across `x86_64`, `aarch64`, `riscv64`, and `s390x`), portable strict C11 (including `--freestanding` for 32-bit MCUs, C libraries, and hot-reloadable `cdylib`s), JavaScript ESM (Node and browser with `.d.ts`), and Python 3 (with `.pyi`).

GC and `@no(gc)` code mix freely in the same program without coloring functions, and pure zero-GC native builds strip the GC runtime automatically. Put `@no(gc)`, `@no(io)`, or `@no(panic)` on a function, module, or package whenever you want a strict boundary.

See [`doc/PARADIGMS.md`](doc/PARADIGMS.md) for the concise language guide and programming paradigms, and [`doc/SPEC.md`](doc/SPEC.md) for the canonical specification.
