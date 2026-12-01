set shell := ["bash", "-euo", "pipefail", "-c"]
set positional-arguments

export PATH := env('HOME') + "/.cargo/bin:" + env('HOME') + "/.local/bin:" + env('HOME') + "/.elan/bin:" + env('PATH')

ril := "./target/debug/ril"
tools_dir := "target/ril-tools"

default:
    @just --list

# First-time setup: install prek hooks and pre-warm ril + cached AOT Ril tools
setup:
    prek uninstall || true
    prek install
    just build-ril
    just build-tools

# --- Compiler & cached AOT Ril tools ---

# Build the ril CLI binary (Cargo incremental no-op when clean)
build-ril:
    cargo build --locked -p ril-cli --bin ril

# Ensure ril exists without invoking Cargo when already built (fast path for hooks/tools)
_ensure-ril:
    @[ -x "{{ril}}" ] || cargo build --locked -p ril-cli --bin ril

# Build a single Ril tool into target/ril-tools/<name> if missing or stale (atomic rename)
_build-tool name: _ensure-ril
    #!/usr/bin/env bash
    set -euo pipefail
    mkdir -p "{{tools_dir}}"
    bin="{{tools_dir}}/$1"
    if [ ! -x "$bin" ] || [ "{{ril}}" -nt "$bin" ] || [ -n "$(find "tools/$1" std -type f -newer "$bin" -print -quit)" ]; then
        tmp="{{tools_dir}}/.$1.tmp.$$"
        trap 'rm -f "$tmp"' EXIT
        echo "[tools] building $1 -> $bin" >&2
        "{{ril}}" build "tools/$1" -o "$tmp"
        mv -f "$tmp" "$bin"
    fi

# Pre-build all Ril repository tools
build-tools:
    @for t in commit_msg doc_check spec_audit conformance_check formal_check bench; do \
        just _build-tool "$t"; \
    done

# Run any cached Ril tool with arbitrary forwarded arguments (e.g. `just tool spec_audit --json`)
tool name *args: (_build-tool name)
    @shift; exec "{{tools_dir}}/{{name}}" "$@"

# --- Named Ril tool entrypoints ---

# Validate a Git commit message file (pure Ril in tools/commit_msg)
commit-msg file: (_build-tool "commit_msg")
    @"{{tools_dir}}/commit_msg" "$1"

# Validate Markdown structure, local links, and Ril EBNF (tools/doc_check)
doc-check *args: (_build-tool "doc_check")
    @"{{tools_dir}}/doc_check" "$@"

# Audit SPEC.md <-> codes.rs parity, E0xxx coverage, and stdlib docs (tools/spec_audit)
spec-audit *args: (_build-tool "spec_audit")
    @"{{tools_dir}}/spec_audit" "$@"

# Run black-box CUT conformance suite (tools/conformance_check)
conformance *args: (_build-tool "conformance_check")
    @"{{tools_dir}}/conformance_check" "$@"

# Run Lean 4 formal proof build, examples, and negative audit probes (tools/formal_check)
formal-check *args: (_build-tool "formal_check")
    @"{{tools_dir}}/formal_check" "$@"

# Run compiler-independent benchmarks (tools/bench)
bench *args: (_build-tool "bench")
    @"{{tools_dir}}/bench" "$@"

# --- Formatting, linting & Rust/Ril verification ---

# Format specific Rust files (used by prek)
fmt-rust *files:
    rustfmt --edition 2024 "$@"

# Check workspace Rust formatting
fmt-rust-check:
    cargo fmt --all --check

# Run workspace Clippy with -D warnings
clippy:
    cargo clippy --workspace --all-targets --locked -- -D warnings

# Format specific Ril files (used by prek)
fmt-ril *files: _ensure-ril
    "{{ril}}" fmt "$@"

# Check Ril formatting for all targets configured in ril.toml
fmt-ril-check: _ensure-ril
    "{{ril}}" fmt --check

# Lint all Ril targets configured in ril.toml
lint-ril: _ensure-ril
    "{{ril}}" lint --deny warnings

# Run all showcase Ril examples
examples: _ensure-ril
    "{{ril}}" run examples/hello
    "{{ril}}" run examples/json_meta
    "{{ril}}" run examples/dag_check

# Run embedded stdlib doc tests
doc-test: _ensure-ril
    "{{ril}}" test --doc std

# Run native Ril tests for the standard library
test-std *args: _ensure-ril
    "{{ril}}" test std "$@"

# Run all native Ril tests discovered from ril.toml (std, examples, tools)
test-ril *args: _ensure-ril
    "{{ril}}" test "$@"

# Validate SPEC.md snippets (parse & access stages)
spec-sync: _ensure-ril
    "{{ril}}" test --sync-spec-md --stage parse
    "{{ril}}" test --sync-spec-md --stage access

# Run combined Ril examples, doctests, and SPEC snippet verification
ril-verify: examples doc-test spec-sync

# --- Test suites (prefers cargo-nextest when available) ---

_cargo-test *args:
    #!/usr/bin/env bash
    set -euo pipefail
    if command -v cargo-nextest >/dev/null 2>&1; then
        exec cargo nextest run "$@"
    else
        exec cargo test "$@"
    fi

# Run core Ril test suites
test-suites:
    just _cargo-test -p ril-test --test suites --locked

# Run full workspace Rust test suite under RIL_GC_STRESS=1
test-workspace:
    RIL_GC_STRESS=1 just _cargo-test --workspace --locked

# Run Ril test suites with stack promotion enabled
test-stack-promote:
    RIL_GC_STRESS=1 RIL_OPT_STACK_PROMOTE=1 just _cargo-test -p ril-test --test suites --locked

# Run deterministic concurrency stress test (10x)
test-concurrency:
    RIL_GC_STRESS=1 cargo nextest run -p ril-test --locked --stress-count 10 -E 'test(/^concurrency_deterministic::/)'

# Run ril-rt Miri and AddressSanitizer suites (requires nightly toolchain)
test-runtime:
    #!/usr/bin/env bash
    set -euo pipefail
    export RUSTUP_TOOLCHAIN=nightly RIL_GC_STRESS=1
    host="$(rustc -vV | awk '/^host:/ {print $2}')"
    cargo miri test -p ril-rt --locked
    RUSTFLAGS=-Zsanitizer=address ASAN_OPTIONS=detect_leaks=1 cargo test -p ril-rt --target "$host" --locked

# --- Lean 4 formal verification & VS Code extension ---

# Build Lean 4 proofs and run access-check + audit
formal-build:
    cd formal && lake build horn-oracle access-check audit
    ./formal/.lake/build/bin/access-check
    ./formal/.lake/build/bin/audit

# Full Lean 4 verification plus Rust Horn oracle interface cross-check
formal-verify: formal-build
    RIL_HORN_ORACLE="$PWD/formal/.lake/build/bin/horn-oracle" just _cargo-test -p ril-test --test interfaces --locked

# Typecheck the VS Code LSP extension
vscode-typecheck:
    #!/usr/bin/env bash
    set -euo pipefail
    if command -v pnpm >/dev/null 2>&1 && [ -d crates/ril-lsp/editors/vscode/node_modules ]; then
        cd crates/ril-lsp/editors/vscode && pnpm run typecheck
    elif command -v pnpm.cmd >/dev/null 2>&1 && [ -d crates/ril-lsp/editors/vscode/node_modules ]; then
        cd crates/ril-lsp/editors/vscode && pnpm.cmd run typecheck
    else
        echo "[skip] vscode typecheck (pnpm or node_modules not found)"
    fi

# --- Composite local CI targets ---

# Local equivalent of the GitHub Actions compiler job
ci-compiler: fmt-rust-check clippy build-ril fmt-ril-check lint-ril test-workspace test-stack-promote test-ril ril-verify doc-check spec-audit test-concurrency
    just conformance --ril-bin "{{ril}}" --only conformance --jobs 4

# Full local CI parity (compiler + runtime Miri/ASan + Lean 4 formal)
ci: ci-compiler test-runtime formal-verify
