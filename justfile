set shell := ["bash", "-euo", "pipefail", "-c"]
set positional-arguments

export PATH := env('HOME') + "/.cargo/bin:" + env('HOME') + "/.local/bin:" + env('HOME') + "/.elan/bin:" + env('PATH')

compiler := "./target/debug/ril"
tools_dir := "target/tools"

default:
    @just --list

# First-time setup: install prek hooks and pre-warm compiler + pure-Ril tools
setup:
    prek uninstall || true
    prek install
    just build-compiler
    just build-tools

# --- Compiler & cached pure-Ril tools ---

# Run any Cargo command inside the `stage0/` Rust workspace
cargo *args:
    cd stage0 && cargo "$@"

# Build the compiler CLI binary (Cargo incremental no-op when clean)
build-compiler:
    cd stage0 && cargo build --locked -p lang-cli --bin ril

# Build release `ril` and pre-bundle sibling `ril_fmt` next to it (zero cold AOT on first fmt)
build-release:
    cd stage0 && cargo build --release --locked -p lang-cli --bin ril
    ./target/release/ril build compiler -O 2 --opt-stack-promote -o ./target/release/ril_fmt

# Ensure compiler exists and is fresh when stage0/crates/ or embedded std/src/**/*.ril changes.
# Prefers `./target/release/ril` when it is already present and up to date with Rust crates
# (relinking only `lang-hir` if an embedded `std/src/**/*.ril` changed) so self-hosted `ril_fmt`
# stays fast without triggering an unexpected cold `--release` build in CI.
_ensure-compiler:
    #!/usr/bin/env bash
    set -euo pipefail
    bin="{{compiler}}"
    if [ "$bin" = "./target/debug/ril" ] && [ -x "./target/release/ril" ]; then
        if [ -z "$(find stage0/crates \( -path stage0/crates/lang-lsp/editors -o -path stage0/crates/lang-cgen-js/npm -o -path stage0/crates/lang-cgen-py/runtime/.venv -o -path stage0/crates/lang-cgen-py/runtime/.mypy_cache -o -path stage0/crates/lang-cgen-py/runtime/.ruff_cache -o -path stage0/crates/lang-cgen-py/runtime/.pytest_cache -o -path stage0/crates/lang-cgen-c/runtime/tests/build -o -path stage0/crates/lang-cgen-c/runtime/.cache -o -path stage0/crates/lang-cgen-c/runtime/compile_commands.json -o -path stage0/crates/lang-rt/staticlib/target -o -path stage0/crates/lang-rt-core/staticlib/target -o -name __pycache__ \) -prune -o -type f -newer ./target/release/ril -print -quit)" ] \
            && [ ! stage0/Cargo.toml -nt ./target/release/ril ] \
            && [ ! stage0/Cargo.lock -nt ./target/release/ril ]; then
            if [ -n "$(find std -path std/tests -prune -o -name '*.ril' -newer ./target/release/ril -print -quit)" ]; then
                (cd stage0 && cargo build --release --locked -p lang-cli --bin ril)
            fi
            exit 0
        fi
    fi
    if [ ! -x "$bin" ] \
        || [ -n "$(find stage0/crates \( -path stage0/crates/lang-lsp/editors -o -path stage0/crates/lang-cgen-js/npm -o -path stage0/crates/lang-cgen-py/runtime/.venv -o -path stage0/crates/lang-cgen-py/runtime/.mypy_cache -o -path stage0/crates/lang-cgen-py/runtime/.ruff_cache -o -path stage0/crates/lang-cgen-py/runtime/.pytest_cache -o -path stage0/crates/lang-cgen-c/runtime/tests/build -o -path stage0/crates/lang-cgen-c/runtime/.cache -o -path stage0/crates/lang-cgen-c/runtime/compile_commands.json -o -path stage0/crates/lang-rt/staticlib/target -o -path stage0/crates/lang-rt-core/staticlib/target -o -name __pycache__ \) -prune -o -type f -newer "$bin" -print -quit)" ] \
        || [ -n "$(find std -path std/tests -prune -o -name '*.ril' -newer "$bin" -print -quit)" ] \
        || [ stage0/Cargo.toml -nt "$bin" ] \
        || [ stage0/Cargo.lock -nt "$bin" ]; then
        if [ "$bin" = "./target/release/ril" ]; then
            (cd stage0 && cargo build --release --locked -p lang-cli --bin ril)
        else
            (cd stage0 && cargo build --locked -p lang-cli --bin ril)
        fi
    fi

# Execute the active fresh `ril` binary (uses `./target/release/ril` when present and fresh).
_run-ril *args: _ensure-compiler
    #!/usr/bin/env bash
    set -euo pipefail
    bin="{{compiler}}"
    if [ "$bin" = "./target/debug/ril" ] && [ -x "./target/release/ril" ]; then
        if [ -z "$(find stage0/crates \( -path stage0/crates/lang-lsp/editors -o -path stage0/crates/lang-cgen-js/npm -o -path stage0/crates/lang-cgen-py/runtime/.venv -o -path stage0/crates/lang-cgen-py/runtime/.mypy_cache -o -path stage0/crates/lang-cgen-py/runtime/.ruff_cache -o -path stage0/crates/lang-cgen-py/runtime/.pytest_cache -o -path stage0/crates/lang-cgen-c/runtime/tests/build -o -path stage0/crates/lang-cgen-c/runtime/.cache -o -path stage0/crates/lang-cgen-c/runtime/compile_commands.json -o -path stage0/crates/lang-rt/staticlib/target -o -path stage0/crates/lang-rt-core/staticlib/target -o -name __pycache__ \) -prune -o -type f -newer ./target/release/ril -print -quit)" ] \
            && [ -z "$(find std -path std/tests -prune -o -name '*.ril' -newer ./target/release/ril -print -quit)" ] \
            && [ ! stage0/Cargo.toml -nt ./target/release/ril ] \
            && [ ! stage0/Cargo.lock -nt ./target/release/ril ]; then
            bin="./target/release/ril"
        fi
    fi
    exec "$bin" "$@"

# Build a single pure-Ril repository tool into target/tools/<name> if missing or stale (atomic rename)
_build-tool name: _ensure-compiler
    #!/usr/bin/env bash
    set -euo pipefail
    mkdir -p "{{tools_dir}}"
    ril_bin="{{compiler}}"
    if [ "$ril_bin" = "./target/debug/ril" ] && [ -x "./target/release/ril" ]; then
        if [ -z "$(find stage0/crates \( -path stage0/crates/lang-lsp/editors -o -path stage0/crates/lang-cgen-js/npm -o -path stage0/crates/lang-cgen-py/runtime/.venv -o -path stage0/crates/lang-cgen-py/runtime/.mypy_cache -o -path stage0/crates/lang-cgen-py/runtime/.ruff_cache -o -path stage0/crates/lang-cgen-py/runtime/.pytest_cache -o -path stage0/crates/lang-cgen-c/runtime/tests/build -o -path stage0/crates/lang-cgen-c/runtime/.cache -o -path stage0/crates/lang-cgen-c/runtime/compile_commands.json -o -path stage0/crates/lang-rt/staticlib/target -o -path stage0/crates/lang-rt-core/staticlib/target -o -name __pycache__ \) -prune -o -type f -newer ./target/release/ril -print -quit)" ] \
            && [ -z "$(find std -path std/tests -prune -o -name '*.ril' -newer ./target/release/ril -print -quit)" ] \
            && [ ! stage0/Cargo.toml -nt ./target/release/ril ] \
            && [ ! stage0/Cargo.lock -nt ./target/release/ril ]; then
            ril_bin="./target/release/ril"
        fi
    fi
    bin="{{tools_dir}}/$1"
    if [ ! -x "$bin" ] || [ "$ril_bin" -nt "$bin" ] || [ -n "$(find "dev/tools/$1" pkgs -type f -newer "$bin" -print -quit)" ]; then
        tmp="{{tools_dir}}/.$1.tmp.$$"
        trap 'rm -f "$tmp"' EXIT
        echo "[tools] building $1 -> $bin" >&2
        "$ril_bin" build "dev/tools/$1" -o "$tmp"
        mv -f "$tmp" "$bin"
    fi

# Pre-build all pure-Ril repository tools in parallel (commit_msg, doc_check, spec_audit, formal_check, bench)
build-tools: _ensure-compiler
    #!/usr/bin/env bash
    set -euo pipefail
    pids=()
    for tool in commit_msg doc_check spec_audit formal_check bench; do
        just compiler="{{compiler}}" _build-tool "$tool" &
        pids+=($!)
    done
    status=0
    for pid in "${pids[@]}"; do
        wait "$pid" || status=1
    done
    exit "$status"

# --- Named tool entrypoints ---

# Validate a Git commit message file (dev/tools/commit_msg)
commit-msg file: (_build-tool "commit_msg")
    @"{{tools_dir}}/commit_msg" "$1"

# Validate Markdown structure, local links, and EBNF grammar (dev/tools/doc_check)
doc-check *args: (_build-tool "doc_check")
    @"{{tools_dir}}/doc_check" "$@"

# Audit SPEC.md <-> codes.rs parity, E0xxx coverage, and stdlib docs (dev/tools/spec_audit)
spec-audit *args: (_build-tool "spec_audit")
    @"{{tools_dir}}/spec_audit" "$@"

# Run Lean 4 formal proof build, examples, and negative audit probes (dev/tools/formal_check)
formal-check *args: (_build-tool "formal_check")
    @"{{tools_dir}}/formal_check" "$@"

# Run compiler-independent benchmarks (dev/tools/bench)
bench *args: (_build-tool "bench")
    @"{{tools_dir}}/bench" "$@"

# Run GC benchmark suite (dev/benches/gc/)
bench-gc *args: (_build-tool "bench")
    @"{{tools_dir}}/bench" --suite gc "$@"

# Run zero-GC benchmark suite (dev/benches/nogc/)
bench-nogc *args: (_build-tool "bench")
    @"{{tools_dir}}/bench" --suite nogc "$@"

# --- Formatting, linting & language verification ---

# Format specific Rust files (used by prek)
fmt-rust *files:
    #!/usr/bin/env bash
    set -euo pipefail
    args=()
    for f in "$@"; do args+=("${f#stage0/}"); done
    cd stage0 && exec rustfmt --edition 2024 "${args[@]}"

# Check workspace Rust formatting
fmt-rust-check:
    cd stage0 && cargo fmt --all --check

# Run workspace Clippy with -D warnings
clippy:
    cd stage0 && cargo clippy --workspace --all-targets --locked -- -D warnings

# Verify fuzz targets compile cleanly
fuzz-check:
    cd stage0 && cargo check --manifest-path fuzz/Cargo.toml --locked

# Run deterministic regression-seed and PRNG smoke fuzzing across solver, typed_diff, fix, rt_graph, and fmt
fuzz-smoke:
    just _cargo-test -p lang-test --test fuzz_smoke --locked

# Format specific source files (used by prek)
fmt-lang *files:
    just compiler="{{compiler}}" _run-ril fmt "$@"

# Check formatting for all targets configured in ril.toml
fmt-lang-check:
    just compiler="{{compiler}}" _run-ril fmt --check

# Lint all targets configured in ril.toml
lint-lang:
    just compiler="{{compiler}}" _run-ril lint --deny warnings

# Run embedded stdlib doc tests
doc-test:
    just compiler="{{compiler}}" _run-ril test --doc std

# Run native tests for the standard library
test-std *args:
    just compiler="{{compiler}}" _run-ril test std "$@"

# Run all native tests discovered from ril.toml (std, pkgs, dev/tools, compiler)
test-lang *args:
    just compiler="{{compiler}}" _run-ril test "$@"

# Generate a searchable API reference for each official package in target/package-docs
doc-packages: _ensure-compiler
    #!/usr/bin/env bash
    set -euo pipefail
    mkdir -p target/package-docs
    pids=()
    for manifest in pkgs/*/ril.toml; do
        pkg="${manifest%/*}"
        just compiler="{{compiler}}" _run-ril doc "$pkg" --expand >"target/package-docs/${pkg##*/}.txt" &
        pids+=($!)
    done
    status=0
    for pid in "${pids[@]}"; do
        wait "$pid" || status=1
    done
    exit "$status"

# Lint official packages, check browser and zero-GC boundaries, and test all backends
test-packages *args: doc-packages
    #!/usr/bin/env bash
    set -euo pipefail
    shopt -s globstar nullglob
    sources=()
    browser_sources=(std/src/json.ril)
    tests=(std/src/**/*_test.ril std/tests/**/*_test.ril pkgs/*/tests/**/*_test.ril)
    for src in std/src/{codec,date,fp,regex}/**/*.ril; do
        [[ "$src" == *_test.ril ]] || browser_sources+=("$src")
    done
    for src in pkgs/*/src/**/*.ril; do
        if [[ "$src" == *_test.ril ]]; then
            tests+=("$src")
        else
            sources+=("$src")
            browser_sources+=("$src")
        fi
    done
    # Thin roots intentionally leave optional submodules out of their import graph.
    echo "[packages] linting ${#sources[@]} package modules and ${#tests[@]} library test modules"
    just compiler="{{compiler}}" _run-ril lint --deny warnings --deny unverified_ffi_contract --deny explicit_panic "${sources[@]}"
    just compiler="{{compiler}}" _run-ril lint --deny warnings --deny unnamed_large_bound --deny silent_range_fallback "${tests[@]}"
    echo "[packages] checking ${#browser_sources[@]} modules for js/browser and zero-GC boundaries"
    tmp_logs="$(mktemp -d)"
    trap 'rm -rf "$tmp_logs"' EXIT
    check_pids=()
    max_checks=8
    idx=0
    for src in "${browser_sources[@]}"; do
        log="$tmp_logs/browser_${idx}.log"
        idx=$((idx + 1))
        (just compiler="{{compiler}}" _run-ril check --target js/browser "$src" >"$log" 2>&1) &
        check_pids+=("$!:$log")
        if [ "${#check_pids[@]}" -ge "$max_checks" ]; then
            IFS=: read -r pid log <<<"${check_pids[0]}"
            check_pids=("${check_pids[@]:1}")
            if ! wait "$pid"; then cat "$log" >&2; exit 1; fi
        fi
    done
    # Mixed modules exercise their @no(gc) entry points in black-box tests.
    for src in std/src/codec/{crc,varint}.ril pkgs/crypto/src/crypto.ril; do
        log="$tmp_logs/nogc_${idx}.log"
        idx=$((idx + 1))
        (just compiler="{{compiler}}" _run-ril check --no gc "$src" >"$log" 2>&1) &
        check_pids+=("$!:$log")
    done
    for entry in "${check_pids[@]}"; do
        IFS=: read -r pid log <<<"$entry"
        if ! wait "$pid"; then cat "$log" >&2; exit 1; fi
    done
    targets=(
        std/src/codec/size_test.ril
        std/tests/codec_test.ril
        std/tests/codec_generation_test.ril
        std/tests/codec_lengths_test.ril
        std/tests/date_test.ril
        std/tests/date_cycle_test.ril
        std/tests/date_limits_test.ril
        std/tests/fp_test.ril
        std/tests/fp_validation_test.ril
        std/tests/json_test.ril
        std/tests/json_template_test.ril
        std/tests/regex_test.ril
    )
    for manifest in pkgs/*/ril.toml; do
        targets+=("${manifest%/*}")
    done
    echo "[packages] testing ${#targets[@]} std/package targets (--backend all, 4 parallel)"
    test_pids=()
    max_pkg_jobs=4
    status=0
    idx=0
    for target in "${targets[@]}"; do
        log="$tmp_logs/test_${idx}.log"
        idx=$((idx + 1))
        (
            echo "[packages] testing $target (--backend all)"
            just compiler="{{compiler}}" _run-ril test "$target" --backend all "$@"
        ) >"$log" 2>&1 &
        test_pids+=("$!:$log")
        if [ "${#test_pids[@]}" -ge "$max_pkg_jobs" ]; then
            IFS=: read -r pid log <<<"${test_pids[0]}"
            test_pids=("${test_pids[@]:1}")
            wait "$pid" || status=1
            cat "$log"
        fi
    done
    for entry in "${test_pids[@]}"; do
        IFS=: read -r pid log <<<"$entry"
        wait "$pid" || status=1
        cat "$log"
    done
    exit "$status"

# Validate SPEC.md, PARADIGMS.md, and README.md snippets (full parse + type + access checking)
spec-sync:
    just compiler="{{compiler}}" _run-ril test --sync-spec-md --stage access
    just compiler="{{compiler}}" _run-ril test --sync-spec-md --stage access doc/PARADIGMS.md
    just compiler="{{compiler}}" _run-ril test --sync-spec-md --stage access README.md

# Run stdlib doctests and doc snippet verification
verify-lang: doc-test spec-sync

# --- Test suites (prefers cargo-nextest when available) ---

_cargo-test *args:
    #!/usr/bin/env bash
    set -euo pipefail
    cd stage0
    if command -v cargo-nextest >/dev/null 2>&1; then
        exec cargo nextest run "$@"
    else
        exec cargo test "$@"
    fi

# Run core compiler test suites (single-process libtest-mimic shares Compiler cache & stdlib OnceLock)
test-suites:
    cd stage0 && cargo test -p lang-test --test suites --locked -- -q

# Run differential Rust lang-syntax <-> self-hosted compiler/ frontend parity check
parity-check:
    just _cargo-test -p lang-driver --test self_hosted_parity --locked

# Run fast unit & integration tests across compiler/runtime/tooling crates (no GC stress, excludes heavy lang-test suites)
test-unit:
    just _cargo-test --workspace --exclude lang-test --locked

# Run full workspace Rust test suite under RIL_GC_STRESS=1
test-workspace:
    RIL_GC_STRESS=1 just _cargo-test --workspace --exclude lang-test --locked
    cd stage0 && RIL_GC_STRESS=1 cargo test -p lang-test --locked -- -q

# Run compiler test suites at OptLevel::Speed with stack promotion enabled
test-opt-speed:
    cd stage0 && RIL_GC_STRESS=1 OPT_LEVEL=speed OPT_STACK_PROMOTE=1 cargo test -p lang-test --test suites --locked -- -q

# Run deterministic concurrency stress test (10x)
test-concurrency:
    cd stage0 && RIL_GC_STRESS=1 cargo nextest run -p lang-test --locked --stress-count 10 -E 'test(/^concurrency_deterministic::/)'

# Run lang-rt and lang-rt-core Miri and AddressSanitizer suites (requires nightly toolchain)
test-runtime:
    #!/usr/bin/env bash
    set -euo pipefail
    cd stage0
    export RUSTUP_TOOLCHAIN=nightly RIL_GC_STRESS=1
    host="$(rustc -vV | awk '/^host:/ {print $2}')"
    cargo miri test -p lang-rt -p lang-rt-core --locked
    RUSTFLAGS=-Zsanitizer=address ASAN_OPTIONS=detect_leaks=1:detect_stack_use_after_return=0 cargo test -p lang-rt -p lang-rt-core --target "$host" --locked

# Run lang-rt-core concurrent tests under ThreadSanitizer (requires nightly toolchain)
test-tsan:
    #!/usr/bin/env bash
    set -euo pipefail
    cd stage0
    export RUSTUP_TOOLCHAIN=nightly
    host="$(rustc -vV | awk '/^host:/ {print $2}')"
    RUSTFLAGS=-Zsanitizer=thread cargo test -Zbuild-std -p lang-rt-core --lib --target "$host" --locked

# Run generated hosted C11 end-to-end tests under ASan + UBSan
c-e2e-san:
    RIL_C_SANITIZE=1 just _cargo-test -p lang-cgen-c --test c_e2e --locked

# --- Lean 4 formal verification & VS Code extension ---

# Build Lean 4 proofs and run access-check + audit
formal-build:
    cd dev/formal && lake build horn-oracle access-check audit
    ./dev/formal/.lake/build/bin/access-check
    ./dev/formal/.lake/build/bin/audit

# Full Lean 4 verification (build + negative audit probes) plus Rust Horn oracle cross-check
formal-verify: formal-check
    #!/usr/bin/env bash
    set -euo pipefail
    (cd dev/formal && lake build horn-oracle)
    export HORN_ORACLE="$PWD/dev/formal/.lake/build/bin/horn-oracle"
    cd stage0
    if command -v cargo-nextest >/dev/null 2>&1; then
        exec cargo nextest run -p lang-test --test interfaces --locked --run-ignored all
    else
        exec cargo test -p lang-test --test interfaces --locked -- --include-ignored
    fi

# Verify modular C11 runtime (compile_commands.json, standalone hosted/freestanding headers, clangd LSP, ASan/UBSan + freestanding unit tests)
c-check:
    python3 stage0/crates/lang-cgen-c/runtime/scripts/check.py

# Lint, format-check, strict-typecheck (mypy), and unit-test (pytest) the modular Python 3.12+ runtime
py-check:
    #!/usr/bin/env bash
    set -euo pipefail
    cd stage0/crates/lang-cgen-py/runtime
    if [ -x .venv/bin/ruff ] && [ -x .venv/bin/mypy ] && [ -x .venv/bin/pytest ]; then
        RUFF=.venv/bin/ruff
        MYPY=.venv/bin/mypy
        PYTEST=.venv/bin/pytest
    elif command -v ruff >/dev/null 2>&1 && command -v mypy >/dev/null 2>&1 && command -v pytest >/dev/null 2>&1; then
        RUFF=ruff
        MYPY=mypy
        PYTEST=pytest
    else
        echo "[FAIL] py-check requires ruff, mypy, and pytest (install into stage0/crates/lang-cgen-py/runtime/.venv or PATH)" >&2
        exit 1
    fi
    "$RUFF" check ril_rt tests
    "$RUFF" format --check ril_rt tests
    "$MYPY" ril_rt tests
    "$PYTEST"

# Typecheck, lint, verify runtime/ sync, and test the TypeScript @ril/runtime and @ril/compiler packages
js-check:
    #!/usr/bin/env bash
    set -euo pipefail
    if [ ! -d stage0/crates/lang-cgen-js/npm/node_modules ]; then
        echo "[skip] js-check (stage0/crates/lang-cgen-js/npm/node_modules not found)"
        exit 0
    fi
    if pnpm --version >/dev/null 2>&1; then
        cd stage0/crates/lang-cgen-js/npm && pnpm run check
    elif command -v cmd.exe >/dev/null 2>&1 && command -v wslpath >/dev/null 2>&1; then
        win_dir="$(wslpath -w "$PWD/stage0/crates/lang-cgen-js/npm")"
        cmd.exe /c "pushd ${win_dir} && node node_modules/@biomejs/biome/bin/biome check packages && cd packages\runtime && node ../../node_modules/typescript/bin/tsc -p tsconfig.core.json --noEmit && node ../../node_modules/typescript/bin/tsc -p tsconfig.node.json --noEmit && node ../../node_modules/typescript/bin/tsc -p tsconfig.json --noEmit && node ../../node_modules/typescript/bin/tsc -p tsconfig.core.json && node ../../node_modules/typescript/bin/tsc -p tsconfig.node.json && node scripts/sync_runtime.mjs --check && node --test test/*.test.ts && cd ..\compiler && node ../../node_modules/typescript/bin/tsc -p tsconfig.json --noEmit && node --test test/rilc.test.ts && popd"
    else
        echo "[skip] js-check (pnpm not available)"
    fi

# Run all three cgen target runtime verification suites (C11, Python 3.12+, JS/TS)
runtime-checks: c-check py-check js-check

# Typecheck the VS Code LSP extension
vscode-typecheck:
    #!/usr/bin/env bash
    set -euo pipefail
    dir="stage0/crates/lang-lsp/editors/vscode"
    if [ ! -d "$dir/node_modules" ]; then
        echo "[skip] vscode typecheck (node_modules not found)"
        exit 0
    fi
    if pnpm --version >/dev/null 2>&1; then
        cd "$dir" && pnpm run typecheck
    else
        tsgo_bin=""
        for candidate in "$dir"/node_modules/.pnpm/@typescript+typescript-linux-*/node_modules/@typescript/typescript-linux-*/lib/tsc; do
            if [ -x "$candidate" ]; then
                tsgo_bin="$candidate"
                break
            fi
        done
        if [ -n "$tsgo_bin" ]; then
            "$tsgo_bin" --noEmit -p "$dir/tsconfig.json"
        elif command -v cmd.exe >/dev/null 2>&1 && command -v wslpath >/dev/null 2>&1; then
            win_dir="$(wslpath -w "$PWD/$dir")"
            cmd.exe /c "pushd ${win_dir} && pnpm run typecheck && popd"
        else
            echo "[skip] vscode typecheck (pnpm or native tsc not found)"
        fi
    fi

# --- Composite local CI targets ---

# Ultra-fast inner loop (~20-30s warm): Rust fmt, clippy, compiler build, Ril fmt/lint, and native Ril tests
check-fast: fmt-rust-check clippy build-compiler fmt-lang-check lint-lang test-lang

# Fast inner-loop local CI (~50s warm): Rust/Ril fmt, clippy, fuzz lockfile check, ril lint, crate unit/integration tests, and native Ril tests
ci-fast: fmt-rust-check clippy fuzz-check build-compiler fmt-lang-check lint-lang test-unit test-lang

# Local equivalent of the GitHub Actions compiler job
ci-compiler: fmt-rust-check clippy fuzz-check build-compiler fmt-lang-check lint-lang test-workspace test-opt-speed test-lang test-packages verify-lang doc-check spec-audit test-concurrency

# Full local CI parity (compiler + runtime Miri/ASan + Lean 4 formal)
ci: ci-compiler test-runtime formal-verify
