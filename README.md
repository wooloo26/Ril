# Ril

A language made for my eyes to read and AI to write.

I designed Ril partly to keep AI-written code in check, and partly for my own taste. I want reading and reviewing code to feel good. It is not just a mashup of ideas I like; it also deliberately strips away language traditions I dislike, all around a single rule: data access should always be traceable. Even GC and manual memory management can live in the same program, clearly separated at the boundary and still easy on the eyes.

It cares about the big things and cuts out the noise. There are no lifetimes, borrow-checker gymnastics, pointer syntax, hidden destructors, class hierarchies, trait boilerplate, or async/sync function coloring to wrestle with. Instead, the compiler stops mutation, aliasing, side effects, errors, and infinite loops from quietly spreading across functions. Everything shows up right where you are reading. If a design gets messy, the signatures start looking ugly on their own, so you notice right away.

Access modes, refinements, and static proofs are all erased at compile time: `@no(gc)` native/C11 code runs at ~1x–2x of C/Rust, and GC native code runs at ~1x–5x.

## 30 keywords

Throwing this many ideas into one language only works if the syntax stays small and distinct concepts stay distinct:

- `type` unifies every type declaration (`type A = B` aliases, `type fn` erased type functions including `-> type nom | sum` and mapped `<sum { ... }>`, `type nom` nominal wrappers with explicit `T::(...)` / `._`, and `type sum` algebraic & GADT sums); `meta[...]` attaches metadata and `ffi(...)` declares foreign boundary namespaces.
- `for`, `loop`, `recur`, `break`, `continue` give loops clean roles: `for` handles terminating iteration and folds, `loop` + `recur(...)` + `break` handles general state/cursor/dual-endpoint loops (termination-checked unless `loop @diverge`), and `return recur target(...)` guarantees constant-stack tail jumps.
- `eff`, `with`, and `with fn` handle dependency injection, local state, and one-shot resumable control flow (`@ctl`) without exceptions or colored async functions.
- `meta` and `<T>` handle compile-time evaluation and reflection in normal Ril syntax — no macros and no separate type-level language.

## Access modes, `derive`, and effects

Deep immutability is the default: plain `let` values and types without `var`/`mut`/`^mut` fields stay immutable automatically. `derive` updates an immutable snapshot through a confined local draft and re-verifies invariants on exit. Function headers carry a 4-level access prefix (`fn`, `ref fn`, `mut fn`, `^mut fn`), live arguments mark `ref`/`mut`/`^mut` at call sites, and effects must match the signature exactly.

```ril
type Counter = .{ var n: int }
eff Clock { fn now_ms() -> int }

fn fresh(n: int) -> new Counter { Counter.{ var n } }
mut fn add_from(mut dst: Counter, ref src: Counter) -> () { dst.n += src.n }
^mut fn share(^mut c: Counter) -> new(^mut c) [^mut; 1]Counter { [^mut c] }
ref fn stamp(ref c: Counter) @Clock -> str { "{Clock::now_ms()}:{c.n}" }

pub fn demo() -> (int, int, str) {
    let frozen = fresh(1)
    let next = frozen |> derive(d) { d.n += 1 } -- `frozen.n` stays 1

    let mut a = fresh(2)
    let mut b = fresh(3)
    add_from(mut b, next) -- immutable passes bare; `mut` marks writes (b.n == 5)
    add_from(mut a, ref b) -- live `b` requires `ref` at call site (a.n == 7)

    let mut alias = share(^mut a) -- shared mutation stays loud (`^mut`) everywhere
    alias[0].n += 10 -- a.n == 17
    -- add_from(mut a, ref alias[0]) -- compile error: `alias[0]` aliases `a`

    with Clock::now_ms = \-> 1700
    (frozen.n, next.n, stamp(ref a)) -- (1, 2, "1700:17")
}
```

## Linear cleanup, refinements, and loops

There are no hidden destructors: resources use `linear type nom` / `linear type sum` (`E0625`) paired with LIFO `defer`, and fallible `!<T, E>` results cannot be ignored (`E0720`). Nominal types always project their payload explicitly via `._`. Value rules live in erased `type fn` refinements (`|>`), `xs[i]` requires a static bounds proof (checked `xs?[i]` returns `?T`), and `for` / `loop` verify termination by default.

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
        defer File::close(h)
        Ok(File::read_size(ref h))
    }
}

-- Loop invariant proves exact output length `n`; `for` fold proves `xs[i]` in-bounds
pub fn build_range(n: Nat) -> new [n]int {
    let mut out: []int = []
    loop 0..n as i
    where Len<out> == i {
        Array::push(mut out, i)
        recur(i + 1)
    }
    out
}

pub fn sum_prefix(xs: []int, n: 0..=Len<xs>) -> int {
    for 0..n as i, 0 as acc {
        acc + xs[i]
    }
}
```

## Compile-time `meta` and erased `type fn`

`meta fn` computes compile-time values and `type fn` computes erased types and zero-cost predicates in the same Ril syntax. Even integer widths (`U8 = 0..=255`) are plain `type` aliases.

```ril
pub type U24 = 0..=0xFFFFFF

pub meta fn has_field(fields: []Meta::Field, name: str) -> bool {
    for fields as f {
        if f.key == name { return true }
    }
    false
}

pub type fn HasId<T: .{ .. }> -> bool {
    has_field(Meta::fields(<T>), "id")
}

pub fn describe<T>(x: T) -> str {
    meta match <T> {
        <int> -> "int:{x}"
        _ -> String::repr(x)
    }
}
```

## Targets, docs, and CLI

Ril compiles to Cranelift native JIT/AOT (`x86_64`, `aarch64`, `riscv64`, `s390x`), strict C11 (including `--freestanding` 32-bit MCUs, static libraries, and `cdylib`s), JS ESM (Node/browser + `.d.ts`), and Python 3 (+ `.pyi`).

- **Guide & paradigms**: [doc/PARADIGMS.md](doc/PARADIGMS.md)
- **Canonical language spec**: [doc/SPEC.md](doc/SPEC.md)
- **CLI, manifest & targets**: [doc/TOOLCHAIN.md](doc/TOOLCHAIN.md)
- **Quick stdlib API lookup**: `ril doc std`, `ril doc std/array`, `ril doc std --no gc`, `ril check --with-lint`
