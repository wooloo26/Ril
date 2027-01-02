# Official Ril Packages (`pkgs`)

Official Ril packages for formats, protocols, compression, cryptography, database/TLS bindings, and specialized data structures. Shared API conventions, macro guidelines, and range-proof rules live in [std/README.md](../std/README.md) (especially [Bounds and allocation](../std/README.md#bounds-and-allocation)).

## Package layout

A package named `p` starts at `src/p.ril`. Omit `[package].entry` for libraries. Put siblings in `src/item.ril` or `src/item/item.ril`. Inside `src/` (including whitebox `src/*_test.ril`), import the package root with `use pkg as P`; in external blackbox `tests/*_test.ril`, import the package by its manifest name (`use p as P`). Re-export selected public names explicitly and keep internal files package-private.

Packages omit explicit `@gc` / `@alloc` annotations on functions (the compiler infers implicit behaviors automatically).

## Host capabilities and FFI

Keep `@io` at the boundary. Pair host handlers with deterministic implementations. Gate platform-specific operations with `Platform::Targets` and scope optional C sources by module via `[[ffi.c]]` in `ril.toml` (`ril help manifest`).

For synchronous `ffi(c)`, use `@no(Effect::Managed)` only when the group excludes Ril GC, suspension and panic. Keep GC-dependent conversions separate from `@no(gc)` foreign calls. Host abort and divergence exclusions require external evidence. See [Deflate](compress/src/deflate.ril).

## Verification

Run `ril check --with-lint --tests <pkg>` on changed packages. Use `tests/*_test.ril` for public behavior and `src/*_test.ril` for internals. Run `just ci-fast`, `just verify-lang`, and `just test-packages`. Report target skips separately.

`ril doc <pkg> --no gc` filters static summaries. Verify concrete callbacks and storage with a compiled caller on each required target. For full-width integers on C11, see the [CBOR tests](cbor/tests/cbor_test.ril).
