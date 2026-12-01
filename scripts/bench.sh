#!/usr/bin/env bash
# Compiler-independent end-to-end Ril benchmark suite.
# Set RIL_BIN=/path/to/ril to benchmark any compiler implementation without Cargo.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if [[ -n "${RIL_BIN:-}" ]]; then
    RIL="$RIL_BIN"
else
    echo "Building release ril CLI..."
    cargo build --release --locked -p ril-cli --bin ril >/dev/null
    RIL="${CARGO_TARGET_DIR:-$ROOT/target}/release/ril"
fi

if [[ ! -x "$RIL" ]]; then
    echo "error: compiler binary not executable: $RIL" >&2
    exit 2
fi

BUILD_FLAGS="${RIL_BENCH_BUILD_FLAGS:---release}"

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

now_ns() {
    local ts
    ts="$(date +%s%N 2>/dev/null || true)"
    case "$ts" in
        ''|*[!0-9]*)
            python3 -c 'import time; print(time.monotonic_ns())'
            ;;
        *)
            printf '%s\n' "$ts"
            ;;
    esac
}

run_bench() {
    local file="$1"
    local name
    name="$(basename "$file" .ril)"
    local exe="$TMP/${name}.bin"
    local t0 t1 t2 c_ms r_ms
    t0="$(now_ns)"
    # shellcheck disable=SC2086
    "$RIL" build $BUILD_FLAGS "$file" -o "$exe"
    t1="$(now_ns)"
    "$exe" >/dev/null
    t2="$(now_ns)"
    c_ms="$(awk -v d="$((t1 - t0))" 'BEGIN { printf "%.2f", d / 1000000.0 }')"
    r_ms="$(awk -v d="$((t2 - t1))" 'BEGIN { printf "%.2f", d / 1000000.0 }')"
    printf "%-28s compile=%8sms  run=%8sms\n" "$name" "$c_ms" "$r_ms"
}

echo "=== Ril Benchmark Suite ($RIL) ==="
for bench in "$ROOT"/conformance/benches/*.ril; do
    run_bench "$bench"
done
