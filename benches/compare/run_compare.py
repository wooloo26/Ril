#!/usr/bin/env python3
"""Cross-language benchmark harness comparing Ril AOT against C (gcc -O3), Rust (rustc -O), and Python 3.

Runs identical warmup + multi-sample median/min timing methodology across all languages,
collects Ril GC telemetry via RIL_GC_STATS=1, optionally saves JSON baselines, and
computes speedup deltas against prior runs.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path


def run_timed(cmd: list[str], warmup: int, runs: int) -> tuple[float, float, float]:
    for _ in range(warmup):
        res = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        if res.returncode != 0:
            raise RuntimeError(f"warmup failed for {cmd}: {res.stderr.decode(errors='replace')}")
    samples_ms: list[float] = []
    for _ in range(runs):
        t0 = time.perf_counter_ns()
        res = subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        t1 = time.perf_counter_ns()
        if res.returncode != 0:
            raise RuntimeError(f"run failed for {cmd}: {res.stderr.decode(errors='replace')}")
        samples_ms.append((t1 - t0) / 1_000_000.0)
    samples_ms.sort()
    med = statistics.median(samples_ms)
    mn = samples_ms[0]
    p95 = samples_ms[min(len(samples_ms) - 1, int((len(samples_ms) - 1) * 0.95))]
    return med, mn, p95


def collect_gc_stats(exe: str) -> dict | None:
    env = os.environ.copy()
    env["RIL_GC_STATS"] = "1"
    res = subprocess.run([exe], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    if res.returncode != 0:
        return None
    for line in res.stderr.decode(errors="replace").splitlines():
        if line.startswith("RIL_GC_STATS "):
            return json.loads(line[len("RIL_GC_STATS "):])
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description="Ril vs C/Rust/Python benchmark suite")
    parser.add_argument("--root", default=".", help="Repository root")
    parser.add_argument("--compiler", default=None, help="Path to ril binary")
    parser.add_argument("--flags", default="--release", help="Ril build flags")
    parser.add_argument("--warmup", type=int, default=2)
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--filter", default="")
    parser.add_argument("--json", default=None, help="Save results JSON")
    parser.add_argument("--compare", default=None, help="Compare Ril median against baseline JSON")
    parser.add_argument("--ril-only", action="store_true", help="Skip C/Rust/Python reference runs")
    args = parser.parse_args()

    root = Path(args.root).resolve()
    benches_dir = root / "benches"
    compare_dir = benches_dir / "compare"

    if args.compiler:
        ril_bin = Path(args.compiler).resolve()
    elif (root / "target/release/ril").is_file():
        ril_bin = root / "target/release/ril"
    else:
        ril_bin = root / "target/debug/ril"

    if not ril_bin.is_file():
        print(f"error: ril binary not found at {ril_bin}", file=sys.stderr)
        return 2

    baseline: dict[str, dict] = {}
    if args.compare and Path(args.compare).is_file():
        data = json.loads(Path(args.compare).read_text())
        for item in data.get("benchmarks", data if isinstance(data, list) else []):
            baseline[item["name"]] = item

    has_gcc = shutil.which("gcc") is not None
    has_rustc = shutil.which("rustc") is not None
    has_py = shutil.which("python3") is not None

    ril_files = sorted(benches_dir.glob("*.ril"))
    if args.filter:
        ril_files = [p for p in ril_files if args.filter in p.stem]

    build_flags = args.flags.split()
    records: list[dict] = []

    with tempfile.TemporaryDirectory(prefix="ril_compare_") as tmp:
        tmp_path = Path(tmp)

        header = (
            f"{'Benchmark':<24} {'Ril(ms)':>9} {'Base':>10} {'C -O3':>9} "
            f"{'Rust -O':>9} {'Py3':>9} {'Ril/C':>8} {'Allocs':>10} {'GC(ms)':>10}"
        )
        print(f"=== Cross-Language Benchmark ({ril_bin.name} {' '.join(build_flags)}, warmup={args.warmup}, runs={args.runs}) ===")
        print(header)
        print("-" * len(header))

        for rf in ril_files:
            name = rf.stem
            ril_exe = tmp_path / f"{name}_ril"
            t0 = time.perf_counter_ns()
            comp = subprocess.run(
                [str(ril_bin), "build", *build_flags, str(rf), "-o", str(ril_exe)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            compile_ms = (time.perf_counter_ns() - t0) / 1_000_000.0
            if comp.returncode != 0:
                print(f"FAILED compiling {rf}: {comp.stderr.decode(errors='replace')}", file=sys.stderr)
                return 1

            ril_med, ril_min, ril_p95 = run_timed([str(ril_exe)], args.warmup, args.runs)
            gc = collect_gc_stats(str(ril_exe))

            c_med = rust_med = py_med = None
            if not args.ril_only:
                c_src = compare_dir / "c" / f"{name}.c"
                if has_gcc and c_src.is_file():
                    c_exe = tmp_path / f"{name}_c"
                    subprocess.run(
                        ["gcc", "-O3", "-march=native", str(c_src), "-lm", "-o", str(c_exe)],
                        check=True,
                    )
                    c_med, _, _ = run_timed([str(c_exe)], args.warmup, args.runs)

                rs_src = compare_dir / "rust" / f"{name}.rs"
                if has_rustc and rs_src.is_file():
                    rs_exe = tmp_path / f"{name}_rs"
                    subprocess.run(
                        ["rustc", "-O", "-C", "target-cpu=native", str(rs_src), "-o", str(rs_exe)],
                        check=True,
                    )
                    rust_med, _, _ = run_timed([str(rs_exe)], args.warmup, args.runs)

                py_src = compare_dir / "python" / f"{name}.py"
                if has_py and py_src.is_file():
                    py_med, _, _ = run_timed(["python3", str(py_src)], max(1, args.warmup - 1), min(args.runs, 5))

            rec = {
                "name": name,
                "compile_ms": round(compile_ms, 2),
                "ril_median_ms": round(ril_med, 3),
                "ril_min_ms": round(ril_min, 3),
                "ril_p95_ms": round(ril_p95, 3),
                "c_median_ms": round(c_med, 3) if c_med is not None else None,
                "rust_median_ms": round(rust_med, 3) if rust_med is not None else None,
                "python_median_ms": round(py_med, 3) if py_med is not None else None,
                "gc": gc,
            }
            records.append(rec)

            base_txt = "-"
            if name in baseline:
                b_ms = baseline[name].get("ril_median_ms") or baseline[name].get("median_ms")
                if b_ms and ril_med > 0:
                    base_txt = f"{b_ms / ril_med:.2f}x"

            c_txt = f"{c_med:.2f}" if c_med is not None else "-"
            rs_txt = f"{rust_med:.2f}" if rust_med is not None else "-"
            py_txt = f"{py_med:.2f}" if py_med is not None else "-"
            ratio_txt = f"{ril_med / c_med:.1f}x" if (c_med and c_med > 0) else "-"
            allocs_txt = str(gc["allocs"]) if gc else "-"
            gc_ms_txt = f"{gc['gc_pause_ms']:.2f}({gc['gc_cycles']})" if gc else "-"

            print(
                f"{name:<24} {ril_med:>9.2f} {base_txt:>10} {c_txt:>9} "
                f"{rs_txt:>9} {py_txt:>9} {ratio_txt:>8} {allocs_txt:>10} {gc_ms_txt:>10}"
            )

    if args.json:
        out_path = Path(args.json)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps({"benchmarks": records}, indent=2) + "\n")
        print(f"\nSaved JSON report to {out_path}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
