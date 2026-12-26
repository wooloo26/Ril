# Ril Compiler Internals

This document describes the internal architecture, lowering passes, and runtime implementation of the reference `ril` compiler. It complements the normative [Language Specification](SPEC.md), the [Programming Paradigms](PARADIGMS.md) guide, and the [Toolchain Guide](TOOLCHAIN.md).

---

## Compilation Pipeline

The workspace compiles Ril packages through a linear crate pipeline:

1. **`lang-source`**: source files, spans, string interner, target/behavior profiles (`CompileTarget`, `NoProfile`), and the canonical 174-code `E0xxx` diagnostic catalog.
2. **`lang-syntax`**: UTF-8 lexer, lossless CST/AST, and structural visitor. Canonical formatting is self-hosted in `compiler/` (`ril_fmt`) and verified by differential Rust-vs-self-hosted parity tests.
3. **`lang-hir`**: package and module DAG resolution, `pub`/`pkg`/`sub` visibility enforcement, local name resolution, embedded standard-library manifest (`lang-std-embed`), and the single-source `PrimitiveSpec` table binding `RuntimeOp`, `BehaviorFlags`, and `MirIntrinsicFlags`.
4. **`lang-solver`**: four-layer static proof solver (EUF/ROW, sparse DBM/clauses/`Tnum`, CoW Dual Simplex LIA, ND stride/`ForallFact`/IEEE-754 `f64`).
5. **`lang-ty`**: bidirectional type checker, compile-time `meta` evaluator, symbolic erased `type` evaluator, refinement and Pack/Unpack verification, Tarjan SCC + LJBA size-change termination analysis, unified `TypeLayout` / `LoweringPlan` (`layout.rs`, `stack_arrays.rs`, `lowering_plan.rs`), and Typed IR (TIR) lowering.
6. **`lang-access`**: static access-mode, provenance, and `alloc_region` Horn solver (paired with Lean 4 proofs in `formal/`), must-consume `linear` and `!<T, E>` obligation checking, effect/state checking, implicit `@gc`/`@alloc`/`@ctl`/`@blocking`/`@panic`/`@abort`/`@diverge` behavioral inference with shortest BFS witness extraction, single-pass `LoweringPlan` population, and `.rili` interface encoding/compatibility checking.
7. **`lang-mir`**: MIR lowering with explicit per-function `MemPolicy` (`StrictFlat`, `StrictArena`, `InferredUnmanaged`, `Managed`), LIFO `with`/`defer` scope lowering, and a three-stage optimization and verification pipeline: High-MIR fixpoint (scalar opt, cross-policy-guarded inlining, abort-only/tail-resumptive `ctl` specialization, `eff fn` monomorphization, flow-sensitive closure defunctionalization) -> Mid-MIR ABI and domain lowering (pending `sret` promotion with `PromoteToGc` bridges, scalar unboxing, stack promotion, active-arena `ArenaBoxF64` rewriting, SSA `MemDomain` inference) -> Low-MIR `compute_nounwind` and unconditional `verify_mem_contracts`, plus unified reachability, feature, and runtime-profile analysis in `ProgramAnalysis`.
8. **Backends & runtimes**:
   - **`lang-cgen-native` + `lang-rt` / `lang-rt-core`**: Cranelift JIT/AOT native code generation paired with either the full GC runtime (generational Immix GC, `num-bigint` arbitrary-precision integers, `corosensei` one-shot `ctl` fibers, panic unwinding; standalone staticlib in `runtime/lang-rt-static`) or the `#![no_std]` zero-GC runtime (`lang-rt-core` / `runtime/lang-rt-core-static`, ~63 KiB native binaries with zero GC, `BigInt`, or `corosensei` symbols).
   - **`lang-cgen-c`**: strict C11 zero-GC backend paired with the embedded single-header runtime `ril_core_rt.h` (including optional `--freestanding` mode, C FFI wrapper generation, and on-demand `@ril-section` tree-shaking driven by `lang_mir::required_runtime_features`).
   - **`lang-cgen-js`**: MIR-to-JS ESM backend paired with the TypeScript `@ril/runtime` and `@ril/compiler` packages in `crates/lang-cgen-js/npm/`, with on-demand runtime section slicing, conditional `node:*` imports, and whole-file `ffi.js`/`devtools.js` elision.
   - **`lang-cgen-py`**: MIR-to-Python 3.10+ backend with generator-trampoline `ctl` runtime, `asyncio` interop, `.pyi` stub emission, and on-demand `@ril-section` slicing (emitting a synchronous `_run_sync` entrypoint with zero `asyncio` import when unused).
9. **Tooling & session contracts**: `lang-session` (lightweight compilation unit/session/worker contract), `lang-lint`, `lang-driver` (package loader, incremental cache, `inspect` & `inspect std` projection, native test runner), `lang-lsp`, `lang-cli`, and `lang-test`.

---

## Zero-GC Lowering and Runtime Architecture

When a function, `sub`, file, or package enforces `@no(gc)` (via `use @no(gc)` in a file or `sub`, function annotations, `ril.toml` `no = ["gc"]`, `--no gc`, or `--target c`), the compiler eliminates GC allocations through coordinated type, MIR, and codegen passes without requiring lifetime syntax or function coloring:

- **Immediate machine integers (`SmallInt`)**: integer expressions whose solver-proved bounds fit inside 63-bit signed `SmallInt` (`-2^62 ..= 2^62 - 1`) lower directly to machine arithmetic without `BigInt` heap promotion.
- **Flat composites & hidden `sret` ABI**: flat `Record`, `Tuple`, `Option`, `Result`, flat `Sum`, and flat `derive` values up to 512 bytes lower onto caller-owned stack slots and cross function returns via a hidden `sret` out-pointer (with `FLAG_HAS_NESTED_PTRS` + pointer-slot masks and double-buffer anti-aliasing across `derive` and `recur`). When GC code calls a zero-GC flat-`sret` function, the boundary transparently evacuates the stack buffer via `lrt_promote_to_gc`.
- **Flow-sensitive closure defunctionalization (`lang-mir/src/defunctionalize.rs`)**: non-escaping closures and closed pure/read-only escaping closures defunctionalize into flat stack tagged unions + static dispatch switches (while escaping mutable `&up`/`&^mut` closures remain GC-allocated).
- **Static effect, abort-only `ctl`, and tail-resumptive `ctl` specialization (`specialize_fn_effects`, `specialize_ctl`)**: direct `eff fn` handlers monomorphize away dynamic handler dispatch; abort-only `ctl ... -> never` handlers lower to direct MIR `Jump` edges with deterministic LIFO `defer` cleanup; and stateless `WithCtlFast` frames combining `fn` and strictly tail-resumptive `ctl` arms (such as `Ring::with_host`) specialize their reachable callee subgraph into direct `FunctionWithEnv` calls with zero coroutine stack and zero heap allocation (enabling `@no(gc)` / `@no(alloc)` / `--target c`).
- **Stack arrays, bump arenas, and manual linear buffers**: non-escaping fixed-size `[N]T` scalar arrays lower to stack slots (`Instruction::StackArrayInit`); `Sys::Arena::{fixed, frame, scoped, in_region}` boundary functions monomorphize flat allocations into bump-arena memory with cross-frame `UNWIND_OOM` LIFO cleanup unwinding and static Horn `alloc_region` escape checking (`E0607`); `Sys::Buffer<T>` stores packed scalars or `Meta::FlatTarget` structs via manual linear allocation; static `bytes` literals emit directly into `.rodata`.
- **Mixed GC/NoGC contracts, root filtering, and runtime auto-stripping**: `verify_mem_contracts` runs unconditionally on reachable `live_rpo` blocks to enforce zero-GC/arena isolation in `StrictFlat`/`StrictArena`, forbid hidden `sret` on address-taken non-`Par::join` functions, and block `MemDomain::Stack` escape from `Managed` returns or GC container stores; `RootLayout::build` excludes definitely non-GC domains (`Scalar`, `Stack`, `Arena`, `ManualBuf`) from stack `RootFrame` slots; and `lang_mir::ProgramAnalysis::compute` computes `live_rpo` reachability, `RuntimeFeatures`, and `RuntimeProfile::{Core, Managed}` once so native AOT builds link `lang-rt-core` automatically when no reachable instruction requires GC, `BigInt`, or `corosensei`.
- **Multi-core TLAB GC, 3-pool M:N concurrency, `SharedCell`, and `io_uring` `Ring`**:
  - `Array::with_split_mut` creates zero-copy `FLAG_SLICE_VIEW` array views with commit-on-unwind scopes.
  - `Par::join` runs truly in parallel on BOTH `@no(gc)` (bounded OS work-stealing pool in `lang-rt-core/src/sync.rs` and C11 `<pthread.h>` in `ril_core_rt.h`) AND GC (`std::thread::scope` in `lang-rt` using per-core 64 KiB Immix TLABs via `GcRuntime::fork_worker` / `merge_worker` coordinated by `SharedHeap::active_workers` and bounded by `SharedHeap::active_par_workers` with inline fallback), always awaiting the sibling branch before propagating panics.
  - `Sync::Mutex`, `Sync::Channel`, and `@gc` lock-free RCU `Sync::SharedCell` (`AtomicU64` slot table in `SharedHeap`) trace all live GC handles as roots during minor and major collections.
  - `std/conc` runs on a 3-pool architecture in `lang-rt/src/conc.rs`: Pool 1 cooperative M:N `corosensei` fibers (inheriting active `ctl` prompt frames via `ctl::run_with_inherited_handlers`, with timer heap + POSIX `poll` fd reactor for non-blocking `Net::Tcp`/`Net::Udp`/`Ring::wait`, plus seeded `xorshift64*` PRNG `Conc::sim`), Pool 2 `Par::join` compute threads, and Pool 3 dedicated OS `BlockingPool` threads for `Conc::blocking`.
  - `std/ring` (`lang-rt-core/src/ring.rs` and `ril_core_rt.h`) uses a pre-allocated 256-slot zero-allocation op table with direct Linux `io_uring` syscalls (`SYS_io_uring_setup`/`enter`, `IORING_OP_READ`/`WRITE`/`ASYNC_CANCEL`, exposing the `io_uring` fd for cooperative `POLLIN` integration under `Conc::with_host`) and portable zero-copy `poll`/`read`/`write` fallback.

---

## Layered Proof Solver (`lang-solver`)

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
- **Erased verification exit (`TypeEval`)**: erased `type` functions, refinements, and contracts — produces zero-runtime-cost types or erased scalars over five irreducible built-in primitives in `std/prim.ril` (`Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`). Standard prelude refinements and `Meta` helpers are self-hosted in `std/`.
- **Representation accessibility tiers**: `T.(k)` field projection checks single-field accessibility (the nominal wrapper and the accessed field), while `Meta::fields` requires full structural accessibility of all fields.

---

## `.rili` Interfaces, Incremental Fingerprints, and Resource Blobs

Compiled module interfaces (`.rili`) store erased base `shape` signatures separately from normalized contracts, mode/provenance summaries, behavioral summaries, and effect metadata:

- **Incremental fingerprints**: `.rili` separates `abi_hash` (runtime/type ABI excluding `meta fn` bodies), `eval_hash` plus per-item `eval_items` (transitive static evaluation closures), and `codegen_abi_hash` (native layout and calling convention).
- **Resource deduplication**: `pub` declarative resources are stored in a content-addressed `blobs` table with pathless `"blob:<sha256>"` URIs. Runtime payloads deduplicate by SHA-256 into read-only static `rodata` with zero-copy access.
- **Formal correspondence**: The access-mode and provenance Horn model in `lang-access` is validated against Lean 4 proofs and the `horn-oracle` checker in `formal/`.
