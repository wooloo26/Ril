# Ril

A language made for my eyes to read and AI to write.

I designed Ril partly to keep AI-written code in check, and partly for my own taste. I want reading and reviewing code to feel good. It is a deliberate mashup of ideas I like from other languages and libraries, stripped of the traditions I dislike, unified around one rule: data access, mutation, aliasing, effects, and resource cleanup should always stay traceable right where you are reading.

Access modes, refinements, and static proofs are erased at compile time: `@no(gc)` native/C11 code runs at ~1x–2x of C/Rust, and GC native code runs at ~1x–5x.

## What's in the mashup

Surprisingly, putting all of these in one language did not pile up the cognitive load. The pieces fit together far more cleanly than they have any right to.

- **Pony / Go / Trio / Rayon / sans-I/O / FoundationDB**: capability-safe concurrency & fork-join parallelism (disjoint writes, portability, scoped task trees, parallel joins), sans-I/O protocol cores, and deterministic simulated host handlers
- **Rust / Hylo / Vale**: exclusive mutation and mutable value semantics, without lifetimes or pointer syntax
- **Immer / Clojure / Swift**: deep immutability by default and copy-on-write snapshot drafts (`derive`)
- **Koka / Eff / OCaml 5 / Frank**: one-shot algebraic effects & lexical handlers (`eff`, `@ctl`, `with`), no `async`/`sync` coloring
- **D / Nim / Zig / Odin / Austral / Linear Haskell**: uncolored `@no(gc)` / `@no(alloc)` / `@no(panic, ...)` boundaries, explicit `defer` / `defer?`, must-consume `linear` types, `comptime`-style `meta`, arenas, and freestanding C11
- **Liquid Haskell / F\* / Dafny / Ada / Idris 2**: erased refinement types, integer ranges, `where` contracts & `Pre<x>`, 0-quantity erased indices, proved bounds, and termination checking by default
- **TypeScript / Elm / PureScript**: flow-sensitive narrowing, literal unions, optional chaining (`?.` / `??`), open record rows (`..`), and mapped record types (`T.[k]`, `KeyOf`)
- **ML / OCaml / Haskell / Elixir / Clojure**: expression-oriented ADTs & GADTs, exhaustive `match`, explicit nominal wrappers (`._`), `where` clauses, pipelines (`|>`), and `loop`/`recur`
- **MetaOCaml / Scheme / Racket / Erlang**: typed hygienic quoting (`quote` / `macro`), syntax pattern matching, domain macros, and declarative bit layouts (`macro(bits)`)

## Innovation

**Static access modes without ownership or lifetimes (Lean 4-verified Horn model)**: decouples static read/write/sharing authority (`ref`, `mut`, `^mut`, `new`, `via`) and return provenance (`-> ref(...)`, `-> new(^mut ...)`, `-> via(...)`) from memory management. Plain bindings share deeply immutable snapshots instead of moving; `via` provides static mode polymorphism without duplicating APIs; core access and provenance soundness are mechanically proved in [dev/formal/](dev/formal/).

## Targets & docs

Compiles to Cranelift native JIT/AOT (`x86_64`, `aarch64`, `riscv64`, `s390x`), strict hosted/freestanding C11 (`cdylib` / static libs), JS ESM (Node/browser + `.d.ts`), and Python 3 (+ `.pyi`).

- **Language guide & paradigms**: [doc/PARADIGMS.md](doc/PARADIGMS.md)
- **Standard library & official packages**: [std/README.md](std/README.md), [pkgs/README.md](pkgs/README.md)
- **Live CLI, manifest, target & API lookup**: `ril --help`, `ril help manifest`, `ril help targets`, `ril doc std`, `ril doc std/<mod> --signatures-only`, `ril doc std --no gc`
