#!/usr/bin/env python3
"""Verify the modular C11 runtime: compile_commands.json, standalone & freestanding header checks,
clangd + ClangTidy LSP diagnostics, and ASan/UBSan + freestanding native C11 unit tests."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

RUNTIME_DIR = Path(__file__).resolve().parent.parent
INCLUDE_DIR = RUNTIME_DIR / "include"
TESTS_DIR = RUNTIME_DIR / "tests"
BUILD_DIR = TESTS_DIR / "build"

MODULAR_HEADERS = [
    "ril_rt_core.h",
    "ril_rt_math_fmt.h",
    "ril_rt_ffi.h",
    "ril_rt_sys_buf.h",
    "ril_rt_arena.h",
    "ril_rt_collections.h",
    "ril_rt_os_host.h",
    "ril_rt_time.h",
    "ril_rt_atomics.h",
    "ril_rt_par_sync.h",
    "ril_rt_aio.h",
    "ril_rt_static_irq.h",
    "ril_rt.h",
]

STRICT_FLAGS = [
    "-std=c11",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wpedantic",
    "-Wshadow",
    "-Wconversion",
    "-Wstrict-prototypes",
    "-Wmissing-prototypes",
]


def run(cmd: list[str], cwd: Path | None = None) -> None:
    res = subprocess.run(cmd, cwd=cwd, text=True, capture_output=True)
    if res.returncode != 0:
        sys.stderr.write(f"[FAIL] {' '.join(cmd)}\n")
        if res.stdout:
            sys.stderr.write(res.stdout)
        if res.stderr:
            sys.stderr.write(res.stderr)
        sys.exit(res.returncode)


def generate_compile_commands(cc: str) -> None:
    entries: list[dict[str, Any]] = []
    inc = str(INCLUDE_DIR)
    for hdr in MODULAR_HEADERS:
        hdr_path = INCLUDE_DIR / hdr
        entries.append(
            {
                "directory": str(RUNTIME_DIR),
                "file": str(hdr_path),
                "arguments": [
                    cc,
                    "-x",
                    "c-header",
                    *STRICT_FLAGS,
                    f"-I{inc}",
                    "-fsyntax-only",
                    str(hdr_path),
                ],
            }
        )
    for test_c in sorted(TESTS_DIR.glob("*.c")):
        args = [cc, *STRICT_FLAGS, f"-I{inc}"]
        if test_c.name == "test_freestanding_core.c":
            args.extend(["-DRIL_FREESTANDING=1", "-DRIL_FREESTANDING_SW_ATOMICS", "-ffreestanding"])
        args.extend(["-c", str(test_c)])
        entries.append(
            {
                "directory": str(RUNTIME_DIR),
                "file": str(test_c),
                "arguments": args,
            }
        )
    cc_json = RUNTIME_DIR / "compile_commands.json"
    cc_json.write_text(json.dumps(entries, indent=2) + "\n", encoding="utf-8")


def check_standalone_headers(compilers: list[str]) -> None:
    with tempfile.TemporaryDirectory(prefix="ril_c_hdr_check_") as tmp:
        tmp_dir = Path(tmp)
        for hdr in MODULAR_HEADERS:
            probe = tmp_dir / f"probe_{hdr.replace('.', '_')}.c"
            probe.write_text(
                f'#include "{hdr}"\n'
                "static int ril_probe(void) {\n"
                "    RilCoreRuntime rt;\n"
                "    ril_core_rt_init(&rt);\n"
                "    ril_core_rt_destroy(&rt);\n"
                "    return 0;\n"
                "}\n"
                "int main(void) { return ril_probe(); }\n",
                encoding="utf-8",
            )
            for cc in compilers:
                run([cc, *STRICT_FLAGS, f"-I{INCLUDE_DIR}", "-fsyntax-only", str(probe)])
                run(
                    [
                        cc,
                        *STRICT_FLAGS,
                        "-DRIL_FREESTANDING=1",
                        "-ffreestanding",
                        f"-I{INCLUDE_DIR}",
                        "-fsyntax-only",
                        str(probe),
                    ]
                )
            # Extra freestanding feature branches
            if hdr == "ril_rt_atomics.h":
                for cc in compilers:
                    run(
                        [
                            cc,
                            *STRICT_FLAGS,
                            "-DRIL_FREESTANDING=1",
                            "-DRIL_FREESTANDING_SW_ATOMICS",
                            "-ffreestanding",
                            f"-I{INCLUDE_DIR}",
                            "-fsyntax-only",
                            str(probe),
                        ]
                    )
            elif hdr == "ril_rt_math_fmt.h":
                for cc in compilers:
                    run(
                        [
                            cc,
                            *STRICT_FLAGS,
                            "-DRIL_FREESTANDING=1",
                            "-DRIL_FREESTANDING_LIBM",
                            "-ffreestanding",
                            f"-I{INCLUDE_DIR}",
                            "-fsyntax-only",
                            str(probe),
                        ]
                    )
    print(f"[c-check] standalone hosted + freestanding headers OK ({len(MODULAR_HEADERS)} headers x {len(compilers)} compiler(s))")


def _lsp_send(proc: subprocess.Popen[bytes], payload: dict[str, Any]) -> None:
    assert proc.stdin is not None
    body = json.dumps(payload).encode("utf-8")
    header = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
    proc.stdin.write(header + body)
    proc.stdin.flush()


def _lsp_read(proc: subprocess.Popen[bytes]) -> dict[str, Any]:
    assert proc.stdout is not None
    content_length = 0
    while True:
        line = proc.stdout.readline()
        if not line:
            raise RuntimeError("clangd closed stdout unexpectedly")
        if line in (b"\r\n", b"\n"):
            break
        if line.lower().startswith(b"content-length:"):
            content_length = int(line.split(b":", 1)[1].strip())
    data = proc.stdout.read(content_length)
    return json.loads(data.decode("utf-8"))


def check_clangd() -> None:
    clangd = shutil.which("clangd")
    if clangd is None:
        if os.environ.get("CI"):
            sys.stderr.write("[FAIL] clangd not found in CI environment\n")
            sys.exit(1)
        print("[c-check] skip clangd (not found in PATH)")
        return

    # 1. Fast CLI syntax/AST check across umbrella header and all test C files
    targets = [INCLUDE_DIR / "ril_rt.h", *sorted(TESTS_DIR.glob("*.c"))]
    for target in targets:
        run(
            [
                clangd,
                "--background-index=false",
                "--clang-tidy",
                "--check-lines=1-1",
                f"--compile-commands-dir={RUNTIME_DIR}",
                f"--check={target}",
            ],
            cwd=RUNTIME_DIR,
        )

    # 2. LSP publishDiagnostics pass to actually gate ClangTidy warnings (which --check hides)
    proc = subprocess.Popen(
        [
            clangd,
            "--background-index=false",
            "--clang-tidy",
            "--log=error",
            f"--compile-commands-dir={RUNTIME_DIR}",
        ],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        cwd=RUNTIME_DIR,
    )
    problems: list[str] = []
    try:
        _lsp_send(
            proc,
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "processId": os.getpid(),
                    "rootUri": RUNTIME_DIR.as_uri(),
                    "capabilities": {},
                },
            },
        )
        while True:
            msg = _lsp_read(proc)
            if msg.get("id") == 1:
                break
        _lsp_send(proc, {"jsonrpc": "2.0", "method": "initialized", "params": {}})

        check_files = [*(INCLUDE_DIR / h for h in MODULAR_HEADERS), *sorted(TESTS_DIR.glob("*.c"))]
        for path in check_files:
            uri = path.as_uri()
            text = path.read_text(encoding="utf-8")
            _lsp_send(
                proc,
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didOpen",
                    "params": {
                        "textDocument": {
                            "uri": uri,
                            "languageId": "c",
                            "version": 1,
                            "text": text,
                        }
                    },
                },
            )
            while True:
                msg = _lsp_read(proc)
                if msg.get("method") == "textDocument/publishDiagnostics":
                    params = msg.get("params", {})
                    if params.get("uri") == uri:
                        for diag in params.get("diagnostics", []):
                            sev = diag.get("severity", 1)
                            if sev <= 2:  # Error or Warning
                                rng = diag.get("range", {}).get("start", {})
                                line_no = rng.get("line", 0) + 1
                                code = diag.get("code", "")
                                problems.append(
                                    f"{path.relative_to(RUNTIME_DIR)}:{line_no}: [{code}] {diag.get('message', '')}"
                                )
                        break
            _lsp_send(
                proc,
                {
                    "jsonrpc": "2.0",
                    "method": "textDocument/didClose",
                    "params": {"textDocument": {"uri": uri}},
                },
            )

        _lsp_send(proc, {"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
        _lsp_send(proc, {"jsonrpc": "2.0", "method": "exit", "params": None})
    finally:
        proc.wait(timeout=10)

    if problems:
        sys.stderr.write("[FAIL] clangd/ClangTidy diagnostics:\n")
        for p in problems[:40]:
            sys.stderr.write(f"  {p}\n")
        if len(problems) > 40:
            sys.stderr.write(f"  ... ({len(problems) - 40} more)\n")
        sys.exit(1)
    print(f"[c-check] clangd + ClangTidy LSP diagnostics clean ({len(check_files)} files)")


def run_unit_tests(cc: str) -> None:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    hosted_tests = sorted(
        p
        for p in TESTS_DIR.glob("test_*.c")
        if p.name not in ("test_freestanding_core.c", "test_freestanding_main.c")
    )
    san_flags = ["-fsanitize=address,undefined", "-fno-omit-frame-pointer", "-g", "-O1"]
    for test_c in hosted_tests:
        out_bin = BUILD_DIR / test_c.stem
        run(
            [
                cc,
                *STRICT_FLAGS,
                *san_flags,
                f"-I{INCLUDE_DIR}",
                str(test_c),
                "-pthread",
                "-lm",
                "-o",
                str(out_bin),
            ]
        )
        run([str(out_bin)])

    # Two-TU freestanding test: core compiled strictly freestanding, linked to tiny hosted runner
    fs_core = TESTS_DIR / "test_freestanding_core.c"
    fs_main = TESTS_DIR / "test_freestanding_main.c"
    if fs_core.exists() and fs_main.exists():
        fs_obj = BUILD_DIR / "test_freestanding_core.o"
        fs_bin = BUILD_DIR / "test_freestanding"
        run(
            [
                cc,
                *STRICT_FLAGS,
                "-DRIL_FREESTANDING=1",
                "-DRIL_FREESTANDING_SW_ATOMICS",
                "-ffreestanding",
                f"-I{INCLUDE_DIR}",
                "-c",
                str(fs_core),
                "-o",
                str(fs_obj),
            ]
        )
        run([cc, *STRICT_FLAGS, str(fs_main), str(fs_obj), "-o", str(fs_bin)])
        run([str(fs_bin)])

    print(f"[c-check] unit tests passed ({len(hosted_tests)} ASan/UBSan suites + freestanding)")


def main() -> None:
    clang = shutil.which("clang")
    gcc = shutil.which("gcc")
    primary = clang or gcc or shutil.which("cc")
    if primary is None:
        sys.stderr.write("[FAIL] no C11 compiler found (clang/gcc/cc)\n")
        sys.exit(1)
    compilers = [c for c in (clang, gcc) if c is not None] or [primary]

    generate_compile_commands(primary)
    check_standalone_headers(compilers)
    check_clangd()
    run_unit_tests(primary)


if __name__ == "__main__":
    main()
