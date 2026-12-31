# Ril Library Design Rules

These rules apply to the [standard library](../std/) and [official packages](../packages/). [SPEC.md](SPEC.md) defines the language. [TOOLCHAIN.md](TOOLCHAIN.md) describes manifests, targets and build artifacts.

## Module layout

### Standard library

Use `std/` for language primitives, core data structures, numeric and bit operations, text and bytes, host capabilities, concurrency, systems programming and testing.

- Keep imports acyclic. `std/core` has no imports or implicit prelude. Build collections on the value, numeric and bit modules. Layer host capabilities, systems and concurrency above them.
- Every other module except `std/prelude` itself receives the same prelude as user code. Use prelude names directly. Import `std/core` only for additional items or to qualify a name such as `Core::len` when the module defines its own `len`.

### Official packages

Use `packages/` for serialization formats, query and template engines, regular expressions, CLI parsers, cryptographic suites and domain libraries. Group related protocols that share internal types or effects in one package, as in `http/client`, `http/server`, `http/ws` and `http/sse`.

- A library named `<name>` has its root at `src/<name>.ril`. Omit `[package].entry`. Do not use generic root filenames such as `lib.ril`, `index.ril` or `root.ril`.
- Put submodules directly under `src/`. Both `src/client.ril` and a directory entry such as `src/ws/ws.ril` are valid. Repeating the package name in `src/<name>/` fails `E0203`. A submodule can import its package root with `use pkg as Http`.
- Keep the root small. Do not use wildcard `pub use ...::*` or re-export heavy optional modules. This lets the loader bring in optional modules on demand.
- `pub use` cannot widen visibility (`E0201`). Keep internal files package-private with zero root `pub` items and expose selected operations through public wrappers. Within one file, a private `sub` can expose selected `pub` items through explicit re-exports.
- Test public APIs in `tests/*_test.ril` using `use <name>` or `use <name>/<submodule>`. Reserve `src/*_test.ril` for package-internal invariants.

## Public APIs

### Names

Use singular `snake_case` nouns for packages and module filenames that yield valid `PascalCase` names (`option.ril` → `Option`). Reserve plurals for mass or collection nouns such as `bytes` and `bits`. Avoid adjectives and gerunds.

When a module or `sub` centers on one type, give both the same name, as in `Option<T>` and `Option::map`. Group stateful operations in companion namespaces such as `Bytes::Cursor::next`. Omit redundant prefixes on members, as in `Json::Value`. Seal internal representations and effects at the narrowest appropriate scope with `(sub)` or `(pkg)`.

Spell out words such as `capacity`, `position`, `options`, `message`, `leading_zeros` and `receive`. Use established short forms for Ril primitives and keywords, computing and protocol terms (`io`, `fs`, `tcp`, `utf8`, `fd`, `ms`, `be`, `mmio`) and mathematical functions (`abs`, `sqrt`, `atan2`, `fma`). Use `start` and `end` for text and collections, `left` and `right` for shifts and rotations, and `last_` for reverse searches.

| Name | Contract |
| --- | --- |
| `is_*`, `has_*`, `contains` | Pure boolean predicate that never panics |
| `assert_*`, `expect_*`, `check_*` | Test assertion that panics or records a failure |
| `to_<target>`, `from_<source>` | Conversion from or to the module's primary type |
| `as_<type>` | Non-consuming projection returning `?<type>` without coercion |
| `into_<target>` | Consuming transfer of a linear resource |
| `*_into` | Allocation-free write into a caller-provided `mut` buffer |
| `parse*`, `format*` | Parse text or bytes into a value, or format a value for people |
| `encode*`, `decode*` | Convert between values and a wire format or schema |
| `*_bytes`, `*_text` | Raw bytes or UTF-8 text |
| `try_*` | Non-blocking synchronization or process operation, or a fallible short-circuiting combinator |

### Signatures and errors

- Give each function one job. Put the data first for `|>` and prefer defaulted parameters over families of `*_with_options` or `*_radix` functions. Use `len` for collection lengths. Pair snapshot combinators with in-place operations such as `modify` and `upsert_mut` for writable entries.
- Use a [type-indexed sum](SPEC.md#type-indexed-sums-pure-gadt) when a request passed as a value determines the result type of a generic operation. Use ordinary sums for values whose tag is discovered while parsing input, and `meta` for a schema known at compile time.
- Use `?T` for one unambiguous absence and `!<T, Error>` for structured failure. Preserve errors instead of collapsing them to `None` or `""`. Public package APIs must not expose `!<T, str>`.
- End error type names with `Error`. Define `pub type sum Error { ... }` and `pub fn message(error: Error) -> str` in the package or submodule that owns the failures. Compose shared variants with `..Lower::Error`.
- Represent manual resources with `linear` types and explicit consumers such as `free`, `close`, `unmap` or `cancel`. Supply a `defer`-safe `cleanup` when needed. For fallible setup, `defer(handle) cleanup(handle)` runs on early exit and disarms when the handle is consumed or returned.
- Publish constants with `pub meta let`. Keep pure functions usable at runtime as ordinary `fn` and reserve `meta fn` for compile-time work. Declare attribute targets and uniqueness with `meta[Meta::AttributeSpec::(...)]`.

### Documentation

Introduce each module in one sentence. Give every public item a `--` contract comment of one sentence, or two for a subtle invariant. Explain behavior the signature leaves open, such as EOF, rounding ties, `NaN`, clamping, complexity or which operation consumes a handle. Use short `ril` doctests for non-obvious idioms and `ril,no_run` examples for host I/O.

## Allocation and effects

Keep scanners, codecs and wire operations usable without GC. Separate operations on caller-provided storage from allocating conveniences. Higher-order functions can inherit allocation from callbacks and effect handlers.

- In `std/`, [the lint configuration](../std/ril.toml) requires `@gc` when a function's own body may allocate on the GC heap and `@alloc` for manual heap allocation alone. Reserve explicit `@no(gc)` and `@no(alloc)` for justified boundaries such as arena scopes.
- In official packages, let the compiler infer ordinary allocation behavior. Check zero-GC modules with `ril check --no gc`. For mixed modules, exercise individual paths in `@no(gc)` tests. Use `@no(alloc)` when the contract excludes both GC and manual heap allocation.
- For a group of allocation-free operations, put `@no(alloc)` after the imports in a private `sub` and re-export the public operations by name. The [LZ4 block codec](../packages/compress/src/lz4.ril) uses this pattern to separate slice operations from allocating helpers.

### Host capabilities and FFI

Group synchronous C declarations with the same contract inside a private `sub`. Put `@no(Effect::Managed)` after the imports when the entire group excludes Ril GC, control suspension and panic. Use `@io` on the individual host operations. Check the [FFI boundary rules](SPEC.md#target-scoped-foreign-declarations) for return values, writable outputs and callbacks. The package checks enable `unverified_ffi_contract` to flag assumptions about host abort and termination.

Keep a GC-dependent conversion outside that group. For example, [Deflate](../packages/compress/src/deflate.ril) passes immutable `bytes` to C with `@no(ctl, panic)` and keeps the buffer-based operations under `@no(Effect::Managed)`. Both contracts allow the host to allocate, block, abort or fail to return. A `defer` can run only if control returns to Ril or Ril unwinds the scope.

- Express file, network, clock and randomness dependencies as `eff` capabilities. Keep ambient `@io` at the host boundary. Pair `with fn host()` with deterministic handlers such as `memory`, `simulate`, `capture`, `fake` or `passthrough`.
- Keep protocol state machines, parsers, codecs and data structures in pure Ril. Keep public types and effects checkable across `native`, `c`, `js/node`, `js/browser` and `py`. Freestanding C11 paths must also work without the GC runtime or OS services.
- Gate platform bridges with `meta[Platform::Targets::(...)]`. For browser-only branches use `Platform::TARGET == "js/browser"`. `Platform::IS_JS` includes Node.js.
- For C integrations, prefer a single vendored C source file with `libs = []` in `[[ffi.c]]`. Scope optional sources by `module`, as in [compress/ril.toml](../packages/compress/ril.toml), so importing `compress/lz4` leaves the Deflate and Zstd bridges out of the build. Provide a deterministic pure-Ril test stub.

## Verification

Run `ril doc std` for an overview, `ril doc std/bytes` for a full API or `ril doc std/bytes --no gc` to filter by allocation behavior. For a local package, `ril doc packages/fp` lists the root and its submodules. Use `--expand` to follow public re-exports from `pkg`, `std` and local submodules. Use `ril doc packages/fp/src/iter.ril --symbol take` for one operation.

Use `ril doc packages/compress/src/lz4.ril --no alloc` to find the slice operations, or `ril doc packages/fp --no gc` to include optional modules. A `poly` result depends on the concrete type, callback or handler. Verify the intended call in a function with the required contract. For an internal C binding, `ril doc packages/sqlite --include-private --symbol step` shows the inherited `@no(Effect::Managed)`.

The `--no` filter uses static behavior summaries. Compile the caller on its intended backend as well. A full-width integer inside a tuple or `Result` may still require boxing on C11. The [CBOR tests](../packages/cbor/tests/cbor_test.ril) exercise `read_head_parts` and `head_argument` together under `@no(alloc)` all the way up to `U64_MAX`.

Every official package must pass `ril fmt --check`, `ril check --with-lint`, `ril test` and `ril doc packages/<name>`. Check optional modules individually because a root check follows imports.

| Command | Coverage |
| --- | --- |
| `just test-std` and `just doc-test` | Standard library tests and embedded doctests |
| `just doc-packages` | Expanded package references under `target/package-docs/` |
| `just test-packages` | Package references, lint with warnings denied for every source module, static browser checks, selected `--no gc` checks and `--backend all` tests |

Count skips separately. C11 runs zero-GC cases and host-specific tests run only on matching targets. The browser check does not launch a browser. The full matrix requires a C compiler, Node.js and Python 3. Native integrations load OpenSSL 3, zlib, Zstandard and SQLite 3. TLS tests use the `openssl` command to create a temporary certificate.
