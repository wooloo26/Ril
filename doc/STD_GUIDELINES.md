# Ril Standard Library Guidelines

Normative design, naming, allocation, and documentation principles for `std/`.

## 1. Scope & Module Layout

- **Belongs in `std/`**: language-coupled primitives, core data structures, numeric/bit/text fundamentals, host capabilities, concurrency, low-level systems primitives, and testing.
- **Belongs outside `std/`**: serialization formats, query/templating/regex engines, CLI parsers, cryptographic suites, and domain wrappers.
- **Acyclic DAG & Prelude**: Layer 0 (`core`) has zero imports and no implicit Prelude; all other `std/*` modules (except `prelude` itself) automatically receive `std/prelude` on equal footing with user code (omitting redundant prelude imports and `Core::` prefixes, keeping `use std/core` only where a module shadows a prelude symbol such as `len` or needs non-prelude `std/core` items). Pure value/numeric/bit modules sit below GC collections, which sit below host capabilities, systems, concurrency, and top-level leaves.
- **Filenames**: `snake_case.ril` mapping to singular `PascalCase` module names (`option`, `result`, `task`, `test`); use plural only for mass/collection nouns (`bytes`, `bits`). Avoid adjectives and gerunds.
- **Companion punning & sealing**: when a module or `sub` centers on one type, give the type and namespace the same name (`Option<T>` + `Option::map`, `Sys::Buffer<T>` + `Sys::Buffer::alloc`, `Bytes::Cursor` + `Bytes::Cursor::next`). Group stateful helpers in companion `sub`s, never repeat the enclosing module/`sub` name inside inner items, and seal internal representations/effects with `(sub)` / `(pkg)`.

## 2. Naming & Abbreviations

- **Full words by default**: spell out names clearly (`compare`, `capacity`, `position`, `offset`, `options`, `message`, `epsilon`, `alphanumeric`, `leading_zeros`, `Sender`, `Receiver`, `receive`).
- **Allowed abbreviations**:
  - Ril keywords and primitives (`fn`, `mut`, `ref`, `via`, `ctl`, `eff`, `meta`, `sub`, `str`, `int`, `f32`, `f64`, `bool`, `len`, `U8`..`U64`, `I8`..`I64`).
  - Universal industry/CS/protocol terms (`io`, `fs`, `os`, `net`, `env`, `ffi`, `tcp`, `udp`, `dns`, `ip`, `utf8`, `ascii`, `hex`, `eof`, `fd`, `id`, `dir`, `cwd`, `stdin`, `stdout`, `stderr`, `sync`, `sys`, `nan`, `ms`, `ns`, `be`/`le`, `mmio`, `irq`, `posix`).
  - Standard mathematical names (`abs`, `min`, `max`, `sqrt`, `pow`, `exp`, `ln`, `sin`, `cos`, `tan`, `atan2`, `asin`, `acos`, `atan`, `log2`, `log10`, `hypot`, `sinh`, `cosh`, `tanh`, `fma`, `floor`, `ceil`, `round`, `trunc`).
- **Errors & direction**: end error types with `Error` (never `*Err`) and expose `message(error)`; use `start`/`end` for text/collections, `left`/`right` for bit shifts/rotations, and prefix `last_` consistently (`last_index_of`, `last_split_once`).

| Form | Meaning |
| :--- | :--- |
| `is_*` / `has_*` / `contains` | Pure `bool` predicate; never panics. |
| `assert_*` / `expect_*` / `check_*` | Test assertion; panics or records failure. |
| `to_<target>` / `from_<source>` | Value conversion from/to the module's primary type. |
| `as_<type>` | Non-consuming, non-coercing projection returning `?<type>`. |
| `into_<target>` | Consuming linear resource transfer. |
| `*_into` | Zero-allocation write into caller-provided `mut` buffer. |
| `parse*` / `format*` | Text/bytes to value, or value to human-readable text. |
| `encode*` / `decode*` | Wire-format or schema codec (`T <-> str/bytes`). |
| `*_bytes` / `*_text` | Raw `bytes` versus UTF-8 `str`. |
| `try_*` | Non-blocking sync/process attempt, or fallible short-circuiting combinator. |

## 3. API Shape, `meta` & Zero-GC Default

- **One job per function**: keep public functions small, orthogonal, and data-first for `|>`; prefer defaulted parameters over `*_with_options` / `*_radix` overload families. Use `len` consistently for collection lengths and expose in-place writable-entry combinators (`modify` / `upsert_mut`) alongside snapshot combinators.
- **Explicit fallibility, sums & resources**: return `?T` for a single unambiguous absence and `!<T, Error>` for structured failures; never collapse errors into `None` or `""`. Compose superset error sums with `..BaseError` rather than duplicating variants, and annotate metadata attribute types with `meta[AttributeSpec::(...)]`. Represent manual handles as `linear` types with explicit consumers (`free`, `close`, `unmap`, `cancel`) and `defer`-safe `cleanup` when needed.
- **Constants & staging**: expose compile-time constants as `pub meta let` without duplicating literals; keep pure runtime-useful functions as regular `fn` (dual-phase) and reserve `meta fn` for compile-time-only work.
- **Zero-GC by default**: omitting `@gc` already means zero GC allocation in the function's own body (and allocation-polymorphic for higher-order/effectful functions). Annotate `@gc` only when the body allocates on the GC heap and `@alloc` only for non-GC OS heap allocation; restrict `@no(gc)` / `@no(alloc)` to genuine region-discharge boundaries (e.g., arenas).
- **Capabilities**: model host I/O with `eff` paired with `with fn host()` and deterministic in-memory `simulate()` / `fake()` / `memory()` / `capture()` handlers; gate target-specific items with `meta[Platform::Targets::(...)]`.

## 4. Documentation Comments

- **Concise & high signal**: one sentence at the top of each module and one concise `--` contract sentence (at most two for subtle invariants) per `pub` item. State only what the signature does not already express (edge cases like `NaN`, rounding ties, EOF, clamping, complexity, linear consumers); add short ```` ```ril ```` doctests (or ```` ```ril,no_run ```` for host I/O) only for non-obvious idioms.
