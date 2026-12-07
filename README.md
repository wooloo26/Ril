# Ril

Ril is a statically typed, expression-oriented, garbage-collected programming language that provides **static access and aliasing control** (`ref`, `mut`, `^mut`, `new`), **one-shot algebraic effects** (`eff`, `ctl`, `with`), **deterministic cleanup and must-consume linear types** (`defer`, `linear`), and **zero-cost erased refinements** discharged by a layered proof solver — without lifetimes or a borrow checker.

> **Status:** Experimental (`v0.1.0`, pre-1.0). The canonical language reference is [`doc/SPEC.md`](doc/SPEC.md).

## A Quick Taste

```ril
use std/io

-- Static refinement invariant and record alias
type Port(1..=65535)
type Server = .{ host: str, port: Port, var hits: int }

-- Algebraic effect: direct operation dispatched dynamically along the call stack
eff Clock {
    fn now_ms() -> int
}

-- Auto-implicit 0-quantity index 'n' proves 'b[i]' in-bounds with zero runtime checks
fn dot(a: [n]int, b: [n]int) -> int {
    recur 0..len(a) as i, 0 as acc {
        recur(i + 1, acc + a[i] * b[i])
    } else {
        acc
    }
}

-- Explicit call-scoped 'mut' write authority; no lifetimes or borrow checker
fn record_hit(mut s: Server) @Clock -> str {
    s.hits += 1
    "{Clock::now_ms()} {s.host}:{s.port::_} (#{s.hits})"
}

fn main() @io -> () {
    with Io::with_host
    with Clock::now_ms = \-> 1700

    let mut srv = Server.{ host: "ril.dev", port: Port::(8080), hits: 0 }
    let line = record_hit(mut srv)

    -- Deeply immutable snapshot + path-targeted functional update via 'derive'
    let snap = clone(ref srv)
    let prod = snap |> derive \mut d -> { d.port = Port::(443) }

    defer Io::println("done: dot={dot([1, 2, 3], [4, 5, 6])}")
    Io::println("{line} -> {prod.host}:{prod.port::_}")
}
```

Output:

```text
1700 ril.dev:8080 (#1) -> ril.dev:443
done: dot=32
```

## Core Design Highlights

- **GC + Static Access Authority** ([`Access Modes, State, and Provenance`](doc/SPEC.md#access-modes-state-and-provenance)): Shared objects are garbage-collected (including cycles) with location-independent identity. Plain bindings are deeply immutable snapshots; `ref` observes live state, `mut` grants exclusive write access, `^mut` marks shared writers, and `new` tracks newly constructed subgraphs.
- **Zero-Cost Refinements & 4-Layer Proof Solver** ([`Static Refinements, Termination, and the Layered Proof Solver`](doc/SPEC.md#static-refinements-termination-and-the-layered-proof-solver)): First-class ranges (`0..n`), sized arrays (`[n]T`), refinement predicates (`|> P`, `|> (\x -> ...)`), Sigma dependent records, `sub`-sealed mutable invariants (Pack/Unpack), and termination measures (`where Rank<...>` / size-change termination) statically eliminate division-by-zero and out-of-bounds panics with zero runtime overhead.
- **Algebraic Effects, `defer`, & `linear` Types** ([`Effects, Continuations, Deferred Cleanup, and Linear Obligations`](doc/SPEC.md#effects-continuations-deferred-cleanup-and-linear-obligations)): `eff` separates direct `fn` operations from one-shot delimited `ctl` continuations, handled dynamically with `with`. `defer` runs deterministic LIFO cleanup on scope exit and unwind, and `linear type` enforces must-consume resources while still allowing call-scoped `ref`/`mut` access.
- **Unified Representation Visibility** ([`Nominal Types, Type Aliases, and Representation Visibility`](doc/SPEC.md#nominal-types-type-aliases-and-representation-visibility)): `sub` and `pkg` seal nominal payloads, root record fields, and sum variants uniformly without duplicating visibility concepts.
- **Two-Exit Compile-Time Layer** ([`Static Computation, Refinements, and Introspection`](doc/SPEC.md#static-computation-refinements-and-introspection)): `meta fn` / `meta let` materialize compile-time constants and run structural `Meta` introspection, while erased `type` functions compute types and verification predicates at zero runtime cost.
- **Cranelift Native Backend & Lean 4 Formal Model**: Compiles to native code via Cranelift JIT/AOT (`ril`), with the access and provenance Horn model cross-checked against Lean 4 proofs in [`formal/`](formal/).

## Quick Start

### Prerequisites

- Rust toolchain pinned in [`rust-toolchain.toml`](rust-toolchain.toml)
- [`just`](https://github.com/casey/just) command runner
- *(Optional)* Lean 4 / `lake` for running formal verification (`just formal-verify`)

### Build and Run Examples

```bash
just build-compiler

./target/debug/ril run examples/hello
./target/debug/ril run examples/json_meta
./target/debug/ril run examples/dag_check
```

### CLI Overview

```bash
ril check <path>       # Type-check and access-check a file or package
ril run <path>         # Compile and run via Cranelift JIT
ril build <path> -o b  # Build a standalone native AOT executable
ril test [path]        # Run native tests, --doc std, or --sync-spec-md
ril fmt [path]         # Format Ril source files
ril lint [path]        # Run static lints (--deny warnings)
ril fix [path]         # Apply automatic lint fixes
ril inspect <path>     # Inspect inferred modes, effects, and proofs
ril lsp                # Start the Language Server Protocol server
```

A VS Code extension is included under [`crates/lang-lsp/editors/vscode`](crates/lang-lsp/editors/vscode).

## Architecture & Repository Map

Compiler pipeline:

```text
source -> syntax -> hir -> dbm + ty + access -> mir -> codegen (Cranelift) + rt
```

- [`doc/SPEC.md`](doc/SPEC.md) — Canonical v0.1.0 language specification and diagnostic index
- [`std/`](std/) — Embedded standard library (28 modules in an acyclic DAG, verified with `just doc-test`)
- [`examples/`](examples/) — Runnable showcase programs (`hello`, `json_meta`, `dag_check`)
- [`formal/`](formal/) — Lean 4 formal access/provenance model and `horn-oracle`
- [`tools/`](tools/) — Pure-Ril repository tooling (`doc_check`, `spec_audit`, `formal_check`, `commit_msg`, `bench`)
- [`AGENTS.md`](AGENTS.md) — Detailed crate layout, contributor rules, and verification workflow

## Verification

```bash
just ci-fast         # Fast local check: fmt, clippy, ril lint, unit & native tests
just verify-lang     # Showcase examples, stdlib doc-tests, and SPEC snippet verification
just doc-check       # Markdown link, anchor, and EBNF grammar validation
just spec-audit      # Bidirectional SPEC <-> diagnostic code parity and stdlib doc audit
just formal-verify   # Lean 4 proof build, negative audit probes, and Rust Horn oracle check
```
