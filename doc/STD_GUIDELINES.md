# Ril Standard Library Guidelines

Normative design, naming, allocation, and documentation rules for `std/`.

## 1. Scope & Module Boundaries

- **Belongs in `std/`**: language-coupled primitives, core data structures, numeric/bit/text fundamentals, host capabilities, concurrency, low-level systems primitives, and the test framework.
- **Belongs outside `std/`**: serialization formats, query/templating/regex engines, CLI argument parsers, cryptographic suites, and opinionated domain wrappers.
- **Single clear identity**: every module owns one cohesive domain; never mix unrelated concepts into a catch-all module or split a single concept across trivial wrapper modules.
- **Strict acyclic DAG**: Layer 0 (`core`) has zero imports; pure value/numeric/bit modules sit below GC collections, which sit below host capabilities, systems, concurrency, and top-level leaves.
- **Pre-1.0 cleanliness**: never add deprecated aliases, compatibility shims, or legacy fallbacks; express only the current canonical design.

## 2. Module, Type & Namespace Structure

- **Filenames**: `snake_case.ril`, mapping to singular `PascalCase` module names (`option`, `result`, `task`, `test`). Use plural only for inherently mass/collection nouns (`bytes`, `bits`). Avoid adjectives and gerunds.
- **Type-and-namespace punning**: when a module or `sub` primarily serves one type, give the type and its module/`sub` the same name (`Option<T>` + `Option::map`, `Sys::Buffer<T>` + `Sys::Buffer::alloc`, `Bytes::Cursor` + `Bytes::Cursor::next`).
- **Companion `sub`s**: group stateful helper types (builders, cursors, resource handles) inside dedicated `sub`s rather than dumping prefixed methods onto the parent module.
- **No name stuttering**: omit the enclosing module or `sub` name from inner items (`Sys::Atomic::Target`, not `Sys::Atomic::AtomicTarget`).
- **Sealing**: seal internal representations with `type(sub)` / `type(pkg)` and capability effects with `eff(sub)` / `eff(pkg)`.

## 3. Naming & Abbreviations

- **Full words by default**: spell out words clearly (`compare`, `capacity`, `position`, `offset`, `options`, `message`, `epsilon`, `alphanumeric`, `leading_zeros`, `Sender`, `Receiver`, `receive`).
- **Allowed abbreviations**:
  - Ril keywords and primitives (`fn`, `mut`, `ref`, `via`, `ctl`, `eff`, `meta`, `sub`, `str`, `int`, `f32`, `f64`, `bool`, `len`, `U8`..`U64`, `I8`..`I64`).
  - Universal industry/CS/protocol terms (`io`, `fs`, `os`, `net`, `env`, `ffi`, `tcp`, `udp`, `dns`, `ip`, `utf8`, `ascii`, `hex`, `eof`, `fd`, `id`, `dir`, `cwd`, `stdin`, `stdout`, `stderr`, `sync`, `sys`, `nan`, `ms`, `ns`, `be`/`le`, `mmio`, `irq`, `posix`).
  - Standard mathematical names (`abs`, `min`, `max`, `sqrt`, `pow`, `exp`, `ln`, `sin`, `cos`, `tan`, `atan2`, `floor`, `ceil`, `round`, `trunc`).
- **Error types**: always end with `Error` (never `*Err`); convert errors to human-readable text via `message(error)`.
- **Constants (`meta let`)**: `SCREAMING_SNAKE_CASE`.
- **Direction & modifiers**: use logical `start`/`end` for text/collections (`trim_start`, `pad_end`); reserve `left`/`right` for bit rotations/shifts. Put `last_` as a prefix consistently (`last_index_of`, `last_split_once`).
- **Ril-native vocabulary**: never project Rust ownership/borrowing/lifetime/`Drop`/`unwrap` terminology onto APIs or docs.

### Prefix & Suffix Contract

| Form | Meaning |
| :--- | :--- |
| `is_*` / `has_*` / `contains` | Pure `bool` predicate; never panics. |
| `assert_*` / `expect_*` / `check_*` | Test assertion; panics or records failure. |
| `to_<target>` / `from_<source>` | Value conversion from/to the module's primary type. |
| `as_<type>` | Non-consuming, non-coercing projection returning `?<type>`. |
| `into_<target>` | Consuming linear ownership transfer. |
| `*_into` | Zero-allocation write into caller-provided `mut` buffer. |
| `parse*` / `format*` | Text/bytes to value, or value to human-readable text. |
| `encode*` / `decode*` | Wire-format or schema codec (`T <-> str/bytes`). |
| `*_bytes` / `*_text` | Raw `bytes` versus UTF-8 `str`. |
| `try_*` | Non-blocking attempt on sync/process primitives, or fallible short-circuiting collection combinator. |

## 4. Single Responsibility & Composability

- **One job per function**: keep public functions small, orthogonal, and data-first for `|>` pipelines. Prefer defaulted parameters over `*_with_options` / `*_radix` / `*_stdin` overload families.
- **No trivial wrappers**: omit one-line facades trivially expressed by built-in syntax (`??`, `recur in(...)`, comprehensions, string interpolation) or direct composition.
- **No silent error swallowing**: never collapse a `Result` error into `None` or replace invalid UTF-8 with `""`. Return `?T` for a single unambiguous absence and `!<T, Error>` for structured failures.
- **No hidden side effects**: keep side effects explicit and minimal (e.g., file copy does not implicitly create parent directories).
- **Linear resources**: represent OS handles and manual allocations as `linear type`s with clear consuming operations (`free`, `close`, `unmap`, `cancel`) and `defer`-safe `cleanup` when best-effort teardown is needed.

## 5. `meta`, Constants & Allocation Annotations

- **Zero runtime constant work**: expose compile-time constants as `pub meta let` (reusable in runtime, `meta`, and `type` stages) rather than zero-argument functions. Never duplicate constant literals; derive related constants via `meta`.
- **Dual-phase pure functions**: keep pure runtime-useful functions as regular `fn` (automatically callable in both runtime and `meta` stages); use `meta fn` only for compile-time-only operations.
- **Zero-GC by default**: omitting `@gc` already means the function's own body performs zero GC allocation — unconditionally zero-GC/zero-alloc for first-order functions, and allocation-polymorphic for higher-order or effectful functions (accepting both GC and `@no(gc)` callbacks/handlers).
  - Mark `@gc` only when the function's own body allocates on the GC heap (implies `@alloc`; never write `@gc @alloc`).
  - Mark `@alloc` only when the function's own body allocates on the OS heap without GC.
  - **Never write redundant `@no(gc)` or `@no(alloc)`** on regular public functions; restrict explicit `@no(gc)` / `@no(alloc)` to genuine region-discharge boundaries (e.g., bump-arena scopes).
- **Capabilities & handlers**: model host I/O with `eff` capabilities paired with `host()` (or `<sub_effect>_host()`) and deterministic in-memory `sim()` / `fake()` / `memory()` / `captured()` handlers. Gate target-restricted APIs declaratively with `meta(Platform::Targets::(...))`.

## 6. Documentation Comments

- **File header**: at most one concise sentence describing the module's scope. No module-directory banners, DAG layer trivia, or ASCII divider lines.
- **Public items**: place one concise `--` contract sentence (at most two for subtle invariants) immediately above every `pub` declaration (with no blank line before `meta(...)` / `-- lint:` / `pub`).
- **High signal only**: state what the signature does not already express — edge-case behavior (`NaN`, rounding ties, EOF, clamping), stability/complexity guarantees, or linear-handle consumers. Never repeat parameter types, effect tags, range bounds, compiler error codes, or implementation trivia.
- **Doctests**: add short ```` ```ril ```` examples only for key idioms or non-obvious protocols, using ```` ```ril,no_run ```` when host I/O prevents execution.
