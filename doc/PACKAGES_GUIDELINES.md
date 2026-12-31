# Official Ril Packages Guidelines

Normative architecture, layout, API, error, and FFI rules for official packages under `packages/`. Complements [STD_GUIDELINES.md](STD_GUIDELINES.md).

## 1. Layout, Same-Name Roots & Thin Facades

- **Same-name package root**: Every official library package `<name>` uses `src/<name>.ril` as its canonical root module (matching directory entry folding `src/<dir>/<dir>.ril`). Never introduce generic root filenames (`lib.ril`, `index.ril`, `root.ril`), and never set `[package].entry` on library packages.
- **No stuttering subdirectories**: Never create a top-level `src/<name>/` subdirectory inside package `<name>` (`E0203`); place submodules directly under `src/` (e.g. `src/client.ril`, `src/ws/ws.ril`).
- **Domain-cohesive multi-module packages**: Group tightly related protocols sharing internal `type(pkg)` / `eff(pkg)` representations into one package (e.g. `http` with `http/client`, `http/server`, `http/ws`, `http/sse`). Keep `src/<name>.ril` thin — **never** `pub use` heavy optional submodules or wildcard `pub use ...::*` so Ril's demand-driven loader preserves zero-cost module-level tree-shaking.
- **Hidden internal files (`E0201`)**: `pub use` cannot widen visibility; place internal helpers in `pkg`-only `.ril` files (zero `pub` items) forwarded via thin `pub fn` wrappers in `src/<name>.ril`, or inside same-file private `sub`s with explicit `pub use`.
- **Black-box tests first**: Place public API tests in `tests/*_test.ril` importing `use <name>` / `use <name>/<submod>`. Reserve `src/*_test.ril` strictly for `pkg`-internal invariants.

## 2. Naming & Documentation

- Inherit all naming, verb, parameter-order (`|>` data-first), defaulted-parameter, companion-punning, and `--` doc-comment conventions from [STD_GUIDELINES.md](STD_GUIDELINES.md).
- Package and submodule names are singular `snake_case` nouns valid as derived `PascalCase` module names; never repeat the enclosing package/module name on inner items (`Json::Value`, not `Json::JsonValue`).
- Every official package must pass `ril check --with-lint`, `ril fmt --check`, `ril test`, and `ril doc packages/<name>`.

## 3. Structured `Error` Sums

- Never expose raw `!<T, str>` in public package APIs.
- Define a structured `pub type sum Error { ... }` (never `*Err`) and `pub fn message(error: Error) -> str` per package/submodule; compose lower-layer error sums with `..Lower::Error`.
- Use `?T` only for a single unambiguous absence; never collapse structured failures into `None` or `""`.

## 4. Uncolored `@no(gc)` Layering & Effect Capabilities

- Follow Ril's zero-GC-by-default rule: do not write spurious `@gc`/`@no(...)` on ordinary functions; keep wire/scanner/codec cores `@no(gc)`-compatible and guard them with `--no gc` tests.
- Model all host I/O, network, clock, and randomness through `eff` paired with `with fn host()` and deterministic in-memory `simulate()` / `fake()` / `passthrough()` handlers; never hardcode `@io` into core logic.
- Guard target-specific host bridges with `meta[Platform::Targets::(...)]`, and gate browser-specific bridges strictly on `Platform::TARGET == "js/browser"` (never `Platform::IS_JS`, which also matches `js/node`).

## 5. Pure-Ril Priority & `[[ffi.c]]` Boundaries

- Keep protocol state machines, codecs, parsers, and data structures 100% pure Ril so they run across all 5 targets (`native`, `c --freestanding`, `js/node`, `js/browser`, `py`).
- When a package wraps a C library (`tls`, `compress`, `sqlite`), keep its public types and `eff` declarations checkable on all targets, prefer single-file vendored C amalgamations declared via `[[ffi.c]]` (scoped per `module` when optional, with `libs = []`), and always supply a pure-Ril deterministic test stub.

## 6. Browsing and verifying packages

Run `ril doc packages/fp` to see the package root followed by its submodules. Use `ril doc packages/fp/src/iter.ril --symbol take` for a single operation. The `--expand` flag follows public re-exports from `pkg` and `std` within the selected API.

- `just doc-packages` writes a text reference for each package to `target/package-docs/`. For example, `fp.txt` covers both the root and the six optional modules.
- `just test-packages` generates the references, lints each source module with warnings denied, checks each module for `js/browser`, verifies selected zero-GC modules with `--no gc`, and runs the package suites with `--backend all`. Modules that mix allocating conveniences and zero-GC operations use `@no(gc)` test functions for the latter.
- The runner reports skips separately. C11 runs zero-GC cases, and target-specific host tests run only on matching backends. The browser check compiles the source without launching a browser.

The native integrations load OpenSSL 3, zlib, Zstandard and SQLite 3 from the host. The TLS tests also use the `openssl` command to create a temporary certificate. Running the full backend matrix requires a C compiler, Node.js and Python 3.
