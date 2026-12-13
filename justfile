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

# Build the compiler CLI binary (Cargo incremental no-op when clean)
build-compiler:
    cargo build --locked -p lang-cli --bin ril

# Ensure compiler exists and is fresh when crates/ or embedded std/ changes
_ensure-compiler:
    #!/usr/bin/env bash
    set -euo pipefail
    if [ ! -x "{{compiler}}" ] || [ -n "$(find crates std -type f -newer "{{compiler}}" -print -quit)" ]; then
        cargo build --locked -p lang-cli --bin ril
    fi

# Build a single pure-Ril repository tool into target/tools/<name> if missing or stale (atomic rename)
_build-tool name: _ensure-compiler
    #!/usr/bin/env bash
    set -euo pipefail
    mkdir -p "{{tools_dir}}"
    bin="{{tools_dir}}/$1"
    if [ ! -x "$bin" ] || [ "{{compiler}}" -nt "$bin" ] || [ -n "$(find "tools/$1" -type f -newer "$bin" -print -quit)" ]; then
        tmp="{{tools_dir}}/.$1.tmp.$$"
        trap 'rm -f "$tmp"' EXIT
        echo "[tools] building $1 -> $bin" >&2
        "{{compiler}}" build "tools/$1" -o "$tmp"
        mv -f "$tmp" "$bin"
    fi

# Pre-build all pure-Ril repository tools (commit_msg, doc_check, spec_audit, formal_check, bench)
build-tools: _ensure-compiler
    @for tool in commit_msg doc_check spec_audit formal_check bench; do just _build-tool "$tool"; done

# --- Named tool entrypoints ---

# Validate a Git commit message file (tools/commit_msg)
commit-msg file: (_build-tool "commit_msg")
    @"{{tools_dir}}/commit_msg" "$1"

# Validate Markdown structure, local links, and EBNF grammar (tools/doc_check)
doc-check *args: (_build-tool "doc_check")
    @"{{tools_dir}}/doc_check" "$@"

# Audit SPEC.md <-> codes.rs parity, E0xxx coverage, and stdlib docs (tools/spec_audit)
spec-audit *args: (_build-tool "spec_audit")
    @"{{tools_dir}}/spec_audit" "$@"

# Run Lean 4 formal proof build, examples, and negative audit probes (tools/formal_check)
formal-check *args: (_build-tool "formal_check")
    @"{{tools_dir}}/formal_check" "$@"

# Run compiler-independent benchmarks (tools/bench)
bench *args: (_build-tool "bench")
    @"{{tools_dir}}/bench" "$@"

# --- Formatting, linting & language verification ---

# Format specific Rust files (used by prek)
fmt-rust *files:
    rustfmt --edition 2024 "$@"

# Check workspace Rust formatting
fmt-rust-check:
    cargo fmt --all --check

# Run workspace Clippy with -D warnings
clippy:
    cargo clippy --workspace --all-targets --locked -- -D warnings

# Verify fuzz targets compile cleanly
fuzz-check:
    cargo check --manifest-path fuzz/Cargo.toml --locked

# Format specific source files (used by prek)
fmt-lang *files: _ensure-compiler
    "{{compiler}}" fmt "$@"

# Check formatting for all targets configured in ril.toml
fmt-lang-check: _ensure-compiler
    "{{compiler}}" fmt --check

# Lint all targets configured in ril.toml
lint-lang: _ensure-compiler
    "{{compiler}}" lint --deny warnings

# Run all showcase examples
examples: _ensure-compiler
    "{{compiler}}" run examples/hello
    "{{compiler}}" run examples/json_meta
    "{{compiler}}" run examples/dag_check

# Run embedded stdlib doc tests
doc-test: _ensure-compiler
    "{{compiler}}" test --doc std

# Run native tests for the standard library
test-std *args: _ensure-compiler
    "{{compiler}}" test std "$@"

# Run all native tests discovered from ril.toml (std, examples, tools)
test-lang *args: _ensure-compiler
    "{{compiler}}" test "$@"

# Validate SPEC.md and PARADIGMS.md snippets (full parse + type + access checking)
spec-sync: _ensure-compiler
    "{{compiler}}" test --sync-spec-md --stage access
    "{{compiler}}" test --sync-spec-md --stage access doc/PARADIGMS.md

# Run combined examples, doctests, and SPEC snippet verification
verify-lang: examples doc-test spec-sync

# --- Test suites (prefers cargo-nextest when available) ---

_cargo-test *args:
    #!/usr/bin/env bash
    set -euo pipefail
    if command -v cargo-nextest >/dev/null 2>&1; then
        exec cargo nextest run "$@"
    else
        exec cargo test "$@"
    fi

# Run core compiler test suites
test-suites:
    just _cargo-test -p lang-test --test suites --locked

# Run fast unit & integration tests across compiler/runtime/tooling crates (no GC stress, excludes heavy lang-test suites)
test-unit:
    just _cargo-test --workspace --exclude lang-test --locked

# Run full workspace Rust test suite under RIL_GC_STRESS=1
test-workspace:
    RIL_GC_STRESS=1 just _cargo-test --workspace --locked

# Run compiler test suites at OptLevel::Speed with stack promotion enabled
test-opt-speed:
    RIL_GC_STRESS=1 OPT_LEVEL=speed OPT_STACK_PROMOTE=1 just _cargo-test -p lang-test --test suites --locked

# Run deterministic concurrency stress test (10x)
test-concurrency:
    RIL_GC_STRESS=1 cargo nextest run -p lang-test --locked --stress-count 10 -E 'test(/^concurrency_deterministic::/)'

# Run lang-rt Miri and AddressSanitizer suites (requires nightly toolchain)
test-runtime:
    #!/usr/bin/env bash
    set -euo pipefail
    export RUSTUP_TOOLCHAIN=nightly RIL_GC_STRESS=1
    host="$(rustc -vV | awk '/^host:/ {print $2}')"
    cargo miri test -p lang-rt --locked
    RUSTFLAGS=-Zsanitizer=address ASAN_OPTIONS=detect_leaks=1:detect_stack_use_after_return=0 cargo test -p lang-rt --target "$host" --locked

# --- Lean 4 formal verification & VS Code extension ---

# Build Lean 4 proofs and run access-check + audit
formal-build:
    cd formal && lake build horn-oracle access-check audit
    ./formal/.lake/build/bin/access-check
    ./formal/.lake/build/bin/audit

# Full Lean 4 verification (build + negative audit probes) plus Rust Horn oracle cross-check
formal-verify: formal-check
    #!/usr/bin/env bash
    set -euo pipefail
    (cd formal && lake build horn-oracle)
    export HORN_ORACLE="$PWD/formal/.lake/build/bin/horn-oracle"
    if command -v cargo-nextest >/dev/null 2>&1; then
        exec cargo nextest run -p lang-test --test interfaces --locked --run-ignored all
    else
        exec cargo test -p lang-test --test interfaces --locked -- --include-ignored
    fi

# Typecheck the VS Code LSP extension
vscode-typecheck:
    #!/usr/bin/env bash
    set -euo pipefail
    if command -v pnpm >/dev/null 2>&1 && [ -d crates/lang-lsp/editors/vscode/node_modules ]; then
        cd crates/lang-lsp/editors/vscode && pnpm run typecheck
    elif command -v pnpm.cmd >/dev/null 2>&1 && [ -d crates/lang-lsp/editors/vscode/node_modules ]; then
        cd crates/lang-lsp/editors/vscode && pnpm.cmd run typecheck
    else
        echo "[skip] vscode typecheck (pnpm or node_modules not found)"
    fi

# --- Composite local CI targets ---

# Fast inner-loop local CI (~20-35s warm): Rust/Ril fmt, clippy, ril lint, crate unit/integration tests, and native Ril tests
ci-fast: fmt-rust-check clippy build-compiler fmt-lang-check lint-lang test-unit test-lang

# Local equivalent of the GitHub Actions compiler job
ci-compiler: fmt-rust-check clippy fuzz-check build-compiler fmt-lang-check lint-lang test-workspace test-opt-speed test-lang verify-lang doc-check spec-audit test-concurrency

# Full local CI parity (compiler + runtime Miri/ASan + Lean 4 formal)
ci: ci-compiler test-runtime formal-verify
