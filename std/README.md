# Ril Standard Library (`std`)

Embedded standard library modules shipped inside the `ril` binary. Use [doc/PARADIGMS.md](../doc/PARADIGMS.md) for language semantics, `ril --help` (`ril help manifest`, `ril help targets`) for CLI/manifests/targets, and `ril doc std` (`ril doc std/<mod> --signatures-only`, `ril doc std/prelude --expand`) for live signatures.

## Module boundaries

`std/` uses the same package layout as ordinary Ril packages (`ril.toml`, `src/`, `tests/`), with flat modules (`src/array.ril`) and multi-file directory modules (`src/fs/fs.ril` + subfiles) auto-embedded into the compiler at build time.

Keep `std` acyclic and free of external C library link dependencies. It provides language primitives, core values and collections, host capabilities, concurrency, testing, and general-purpose pure-Ril foundations. Keep `std/core` import-free. Put heavy protocols, C FFI wrappers, and domain-specific formats in [pkgs](../pkgs/README.md).

Use a `sub` for operations sharing a representation or contract. Keep optional dependencies in separate modules or subfiles. Update primitive bindings when adding compiler-coupled symbols.

## Public APIs

- Name modules with `snake_case` nouns, types with `PascalCase` and operations with precise verbs. Keep familiar abbreviations (`len`, `id`, `ms`, `utf8`) and spell out uncommon ones. Put units in names where ambiguous. Import a module once when it exposes a matching type, as in `use std/fd` with `fd: Fd` and `Fd::raw(ref fd)`.
- Put data first for `|>`. Use `ref` for live reads, `mut` for writes and `via` to preserve the caller's mode. Use `linear` for resources and guard fallible setup with `defer? cleanup(handle)`.
- Use `?T` for absence and `!<T, Error>` for failure. Give errors named variants and a `message` function. Document partial writes, EOF, rounding, saturation and resource consumption in leading `--` comments.
- Use `^` when the first failure ends the operation. When validating independent fields, accumulate all errors in field order and retain the failure tag even for an empty error list. Each fallible result returned by a join still needs inspection or forwarding.
- Pass a single tuple, record or array of zero-argument functions to `Task::join` or `Parallel::join`. Keep callback construction separate from execution when a factory has effects. Wrap a parameterized function in a closure to fix its inputs.
- Use ordinary sums for dynamic data, `meta` for known schemas and GADTs when a request determines its result type.

## Macro APIs

Use `quote fn` for templates and `meta fn` for static calculations. Declare the generated type on the template, and return `quote<T>` from a helper that builds an expression of type `T`. For match arms, name both the subject and the result in `Macro::Arms<Event, str>`. Use `Macro::each` from `std/macro` for complete sequences. With `macro(bits) fn`, callers see an ordinary function signature.

Choose strict inputs when the template needs a value. They preserve source order even when the body reorders or omits fields. Use `quote<T>` to let the caller provide a fragment for insertion with `quote[part]`. Document any skipped or repeated evaluation. Keep domain inputs explicit. A host expression uses `{expr}` and a quotation uses `{quote(expr)}` where the domain grammar requests them. For diagnostics, use the read-only `.view` and avoid including caller source text in logs without making that behavior clear.

A declaration generator can publish names only within the visibility of its invocation. Use `pub macro(...)` for public declarations or `pkg macro(...)` for package declarations. Preserve private helpers in either case. Test the generated API from source and from a compiled interface. Include a caller whose local names conflict with names in the implementation, a failing input, and an empty sequence where the position permits one. For a binary layout, compare its output to an independent numerical reference. Check `@no(gc)` explicitly on allocation-sensitive paths.

## Bounds and allocation

Validate input once and keep the proof in a sealed field, a refined result or a `where` clause. `InBounds<xs>` permits reading an element. `WithinLen<xs>` also permits the end. Use `SameLen<xs>` for a second container and `LenEquals<n>` for a number.

A fixed-length parameter such as `mut dst: [n]U8` already guarantees that writes preserve its length. Keep the contract for the number of elements actually written, such as `U62 |> WithinLen<dst>`. When using a resizable `mut []T` or a buffer handle, spell out any length guarantees the caller relies on.

Use `Nat` for unbounded counts. Check capacity where storage requires it. Explain protocol limits at their definition. Never patch a missing proof with a cap, default, assertion or panic. Test the limit and the first value outside it. Run `ril lint --help` for opt-in integer-bound review rules.

`*_into` names the destination. Fixed-buffer writers share `Bytes::WriteError`. Check allocation separately. Standard library sources follow [std/ril.toml](ril.toml) (`@gc` and `@alloc` are annotated explicitly, while `ril doc` strips them into trailing `-- [gc]` / `-- [alloc]` tags for copy-pasteable signatures). `@no(gc)` permits manual allocation; `@no(alloc)` excludes both. Put shared exclusions after the imports in a `sub`.

## Host capabilities and verification

Keep `@io` at the boundary. Pair host handlers with deterministic implementations (such as `Fs::memory`, `Time::simulate`, `Io::capture`). Gate platform-specific operations with `Platform::Targets`.

Run `ril check --with-lint std`, `just test-std`, `just doc-test`, and `just ci-fast` after changes. Use `ril doc std/<mod> --no gc` to inspect static zero-GC compatibility.
