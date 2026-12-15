# Ril

Ril is an experimental, statically typed, expression-oriented, garbage-collected programming language featuring static access and aliasing control (`ref`, `mut`, `^mut`, `new`), one-shot algebraic effects (`eff`, `ctl`, `with`), deterministic `defer` cleanup, must-consume `linear` types, compile-time `meta` evaluation, and zero-cost erased refinements discharged by a layered proof solver. It compiles to native code via Cranelift and pairs its access/provenance model with Lean 4 formal proofs in [`formal/`](formal/).

```ril
type Counter = .{ var n: int }

-- `new`: unbound object; caller chooses `let` (immutable) or `let mut` (writable)
fn fresh(n: int) -> new Counter {
    Counter.{ n }
}

-- `mut`: non-aliasing write authority; `ref`: live read-only view
fn add_from(mut dst: Counter, ref src: Counter) -> () {
    dst.n += src.n
}

-- `^mut`: retained shared mutation is explicit in both value and signature
fn watch(^mut c: Counter) &^mut &return(^mut c) -> new [^mut; 1]Counter {
    [^mut c]
}

pub fn demo() -> new (int, int, int) {
    let frozen = fresh(1) -- deeply immutable snapshot (`let`)
    let next = frozen |> derive(draft) { draft.n += 1 } -- confined draft; `frozen.n` stays 1

    let mut a = fresh(2) -- exclusive writer (`let mut`)
    add_from(mut a, ref next) -- a.n == 4

    let mut alias = watch(^mut a) -- shared writer tracked via `^mut`
    alias[0].n += 10 -- mutates `a` through shared alias (14)
    -- add_from(mut a, ref alias[0]) -- compile error (E0524): `alias[0]` aliases `a`

    (frozen.n, next.n, a.n) -- (1, 2, 14)
}
```

See [`doc/SPEC.md`](doc/SPEC.md) for the canonical language specification and [`doc/PARADIGMS.md`](doc/PARADIGMS.md) for the programming paradigms guide.
