# Ril Compiler Internals

This document describes the internal architecture and verification algorithms of the reference `ril` compiler. It complements the normative [Language Specification](SPEC.md) and the [Programming Paradigms](PARADIGMS.md) guide: `SPEC.md` specifies what Ril programs mean and what guarantees the language provides, while this document describes how the current compiler implements them.

---

## Compilation Pipeline

The toolchain compiles Ril packages through a linear crate pipeline:

1. **`lang-source`**: source files, spans, string interner, and the canonical 172-code `E0xxx` diagnostic catalog.
2. **`lang-syntax`**: UTF-8 lexer, lossless CST/AST, and structural visitor. Canonical formatting is self-hosted in `compiler/` (`ril_fmt`).
3. **`lang-hir`**: package and module DAG resolution, `pub`/`pkg`/`sub` visibility enforcement, local name resolution, and embedded standard-library manifest.
4. **`lang-dbm`**: four-layer static proof solver (EUF/ROW, sparse DBM/clauses/`Tnum`, CoW Dual Simplex LIA, ND stride/`ForallFact`/IEEE-754 `f64`).
5. **`lang-ty`**: bidirectional type checker, compile-time `meta` evaluator, symbolic erased `type` evaluator, refinement and Pack/Unpack verification, Tarjan SCC + LJBA size-change termination analysis, and Typed IR (TIR) lowering.
6. **`lang-access`**: static access-mode and provenance Horn solver (paired with Lean 4 proofs in `formal/`), must-consume `linear` and `!<T, E>` obligation checking, effect/state checking, implicit `@panic`/`@abort`/`@diverge` behavioral inference, and `.rili` interface encoding/compatibility checking.
7. **`lang-mir`**: MIR lowering, LIFO `with`/`defer` scope lowering, and stack promotion.
8. **`lang-cgen`, `lang-cgen-js` & `lang-rt`**: Cranelift JIT/AOT native code generation (`lang-cgen`) paired with the generational Immix GC, arbitrary-precision integer runtime, `corosensei` one-shot `ctl` fiber runtime, and panic unwinding, alongside the MIR-to-JS ESM backend (`lang-cgen-js`).

---

## Layered Proof Solver (`lang-dbm`)

Refinement predicates, bounds checks, and contracts lower to Negation Normal Form (NNF) and are discharged across four deterministic, bounded solver layers:

- **Layer 0 (`EufTable`)**: Dedicated congruence closure isolated from the integer atom table, versioned McCarthy `Select`/`Store`/`Swap` read-over-write (ROW) reasoning, and greedy distinct-key Map/Set cardinality cliques proving `Len<c> >= k`.
- **Layer 1 (Sparse Potential DBM, Clauses, `IsTag`, & `Tnum`)**: Sparse potential difference-bound graph over `int` values, nested fields, and `Len<...>` terms, augmented with canonical disequalities (`a - b != k`), bounded disjunctive `||`/`!=` clauses, sum-variant tag tracking (`IsTag` / `!IsTag`), infinite-prefix signed known-bits `Tnum` (`&`, `|`, `^`, `~`, power-of-two detection), exact truncating `/` and `%` toward zero in LIA, and unconditional arithmetic floor `>>` / `<<` (`2^s * q <= a <= 2^s * q + 2^s - 1`).
- **Layer 2 (CoW Incremental Dual Simplex LIA)**: Copy-on-Write exact-rational Dual Simplex augmented with root Gomory cuts, bounded Branch-and-Bound, bounded Nelson–Oppen equality/bound propagation, and row-interval tightening (arithmetic overflow never returns false `unsat`).
- **Layer 3 (ND Stride, `ForallFact`, & Strict IEEE-754 `f64`)**: Targeted ND product/stride bounds `f_0 * ... * f_{k-1} <= rhs` (`2 <= k <= 4`), quantified `ForallFact` container invariants (`All<xs, P>`, refined array elements preserved across indexing, `push`, `xs[i] = v`, and permutations `swap`/`reverse`/`sort`/`sort_by`), and a strict IEEE-754 `f64` classification, interval, and transitive-relational domain (`NonNaN`, `Finite`, `NonZeroF`, `PositiveF`, `NonNegF`, `BetweenF`, `UnitInterval`, `IffNaN`, `IffFinite`, outward-rounded integer conversions, `+0.0 == -0.0` equality soundness, and `f64` range types).
- **Post-fixpoint-verified loop widening**: `recur` loops perform bounded widening `W = S_1 ∇ S_2` guarded by a mandatory inductiveness check (`subsumes(W, S_0) && subsumes(W, F(W))`) with bounded shrinking retries and sound fallback.

Failed obligations emit minimal zero-seeking counterexamples and relevant context slices.

---

## Termination Analysis (`lang-ty`)

Automatic termination checking for `recur` loops and named recursive functions combines explicit `where recur(...)` verification with multi-node **Tarjan SCC decomposition** and **Lee–Jones–Ben-Amram (LJBA)** rectangular size-change matrix closure:

- Automatically proves termination for direct and mutual recursion over bounded integer counters, collection lengths, range widths, and acyclic deeply immutable strictly positive algebraic substructures.
- Never traverses sealed representations or mutable/shared GC-cyclic spines (preventing unsound termination claims on cyclic object graphs).
- Clears implicit `@diverge` when proved terminating, while preserving call-stack `@abort` on runtime recursive call cycles (`recur` lowers to constant-space jumps and never overflows the call stack).

---

## Static Layer Internals

The compiler implements Ril's unified static layer with two exits into runtime code:

- **Materialization exit (`MetaValue`)**: `meta fn`, `meta let`, `meta expr`, `meta(...)` — produces deeply immutable runtime snapshots under a deterministic step budget (`E0811`).
- **Erased verification exit (`TypeEval`)**: erased `type` functions, refinements, and contracts — produces zero-runtime-cost types or erased scalars over five irreducible built-in primitives in `std/core.ril` (`Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`). Standard prelude refinements (`Nat`, `Positive`, `Byte`, `UnicodeScalar`, `NonZero`, `Between`, `InBounds`, `Finite`, `NonNaN`, `IsSome`, `IsOk`, etc.) and `Meta` helpers (`field_keys`, `sum_tags`, `has_default`, `assert`, `compile_error`, target predicates) are self-hosted in `std/`.
- **Representation accessibility tiers**: `T.(k)` field projection checks single-field accessibility (the nominal wrapper and the accessed field), while `Meta::fields` requires full structural accessibility of all fields.

---

## `.rili` Interfaces, Incremental Fingerprints, and Resource Blobs

Compiled module interfaces (`.rili`) store erased base `shape` signatures separately from normalized contracts, mode/provenance summaries, and effect metadata:

- **Incremental fingerprints**: `.rili` separates `abi_hash` (runtime/type ABI excluding `meta fn` bodies), `eval_hash` plus per-item `eval_items` (transitive static evaluation closures), and `codegen_abi_hash` (native layout and calling convention).
- **Resource deduplication**: `pub` declarative resources are stored in a content-addressed `blobs` table with pathless `"blob:<sha256>"` URIs. Runtime payloads deduplicate by SHA-256 into read-only static `rodata` with zero-copy access.
- **Formal correspondence**: The access-mode and provenance Horn model in `lang-access` is validated against Lean 4 proofs and the `horn-oracle` checker in `formal/`.
