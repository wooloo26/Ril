# Ril Library Design

Use [PARADIGMS](PARADIGMS.md) for language semantics, `ril --help` (`ril help manifest`, `ril help targets`) for CLI/manifests/targets, and `ril doc` for signatures.

## Module boundaries

Keep `std` small and acyclic. It provides language primitives, general-purpose values and collections, host capabilities, concurrency and testing. Keep `std/core` import-free. Use prelude names directly (`ril doc std/prelude --expand`) and run `ril doc std` for the live module catalog. Put formats, protocols and domain policy in `packages`.

Use a `sub` for operations sharing a representation or contract. Keep optional dependencies in separate modules. Register new standard modules in [the embedded source list](../crates/lang-std-embed/src/lib.rs) and update [primitive bindings](../crates/lang-hir/src/builtins.rs) when needed.

A package named `p` starts at `src/p.ril`. Omit `[package].entry` for libraries. Put siblings in `src/item.ril` or `src/item/item.ril`. Inside `src/` (including whitebox `src/*_test.ril`), import the package root with `use pkg as P`; in external blackbox `tests/*_test.ril`, import the package by its manifest name (`use p as P`). Re-export selected public names explicitly. Keep internal files package-private.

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

`*_into` names the destination. Fixed-buffer writers share `Bytes::WriteError`. Check allocation separately. Follow [std lint policy](../std/ril.toml) for `@gc` and `@alloc`. Packages normally infer them. `@no(gc)` permits manual allocation. `@no(alloc)` excludes both. Put shared exclusions after the imports in a `sub`.

## Host capabilities and FFI

Keep `@io` at the boundary. Pair host handlers with deterministic implementations. Gate platform-specific operations with `Platform::Targets` and scope optional C sources by module.

For synchronous `ffi(c)`, use `@no(Effect::Managed)` only when the group excludes Ril GC, suspension and panic. Keep GC-dependent conversions separate from `@no(gc)` foreign calls. Host abort and divergence exclusions require external evidence. See [Deflate](../packages/compress/src/deflate.ril).

## Verification

Run `ril check --with-lint` on changed modules. Use `tests/*_test.ril` for public behavior and `src/*_test.ril` for internals. Run `just ci-fast`, `just verify-lang` and `just test-packages`. Report target skips separately.

`ril doc PATH --no gc` filters static summaries. Verify concrete callbacks and storage with a compiled caller on each required target. For full-width integers on C11, see the [CBOR tests](../packages/cbor/tests/cbor_test.ril).
