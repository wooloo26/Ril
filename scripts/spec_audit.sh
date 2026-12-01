#!/usr/bin/env bash
# Thin host shim for the pure-Ril Stage0-compiled `tools/spec_audit` verifier.
# Compiles `tools/spec_audit` with RIL_BIN (Stage0), drops a temporary manifest,
# and executes the native Ril binary to audit doc/SPEC.md and E0xxx traceability.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

RIL="${RIL_BIN:-}"
if [[ -z "$RIL" ]]; then
    if [[ -x "$ROOT/target/release/ril" ]]; then
        RIL="$ROOT/target/release/ril"
    elif [[ -x "$ROOT/target/debug/ril" ]]; then
        RIL="$ROOT/target/debug/ril"
    else
        echo "error: set RIL_BIN or build target/{debug,release}/ril first" >&2
        exit 2
    fi
fi

TMP="$(mktemp -d)"
MANIFEST="$ROOT/.ril_spec_audit_manifest.txt"
cleanup() {
    rm -rf "$TMP"
    rm -f "$MANIFEST"
}
trap cleanup EXIT

{
    echo "SPEC:doc/SPEC.md"
    for f in tests/*.ril; do
        [[ -f "$f" ]] && echo "SUITE:$f"
    done
    for f in conformance/compile_fail/*.md; do
        [[ -f "$f" ]] && echo "COMPILE_FAIL:$f"
    done
    for f in conformance/cases/*/case.toml; do
        [[ -f "$f" ]] && echo "CASE:$f"
    done
} > "$MANIFEST"

BACKEND="${RIL_AUDIT_BACKEND:-aot}"
if [[ "$BACKEND" == "jit" ]]; then
    "$RIL" run --backend jit "$ROOT/tools/spec_audit"
else
    EXE="$TMP/spec_audit.bin"
    "$RIL" build "$ROOT/tools/spec_audit" -o "$EXE"
    "$EXE"
fi
