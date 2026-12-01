"""CLI entrypoint for black-box Ril compiler conformance verification."""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path

from conformance_check.profile import TIERS, CutProfile, load_profile
from conformance_check.runner import (
    RunReport,
    diff_reports,
    run_conformance,
    run_horn_oracle_crosscheck,
)

PROJECT = Path(__file__).resolve().parents[2]


def find_root(start: Path) -> Path:
    for candidate in (start, *start.parents):
        if (candidate / "doc" / "SPEC.md").is_file() and (candidate / "tests").is_dir():
            return candidate
    return start


def _default_ril_bin(root: Path) -> Path:
    env_bin = os.environ.get("RIL_BIN")
    if env_bin:
        return Path(env_bin)
    suffix = ".exe" if os.name == "nt" else ""
    for rel in (f"target/debug/ril{suffix}", f"target/release/ril{suffix}"):
        candidate = root / rel
        if candidate.is_file():
            return candidate
    return root / f"target/debug/ril{suffix}"


def _print_summary(report: RunReport) -> None:
    card = report.scorecard()
    summary = card["summary"]
    print(
        f"CUT: {report.compiler_bin} (profile={report.profile_name}) — "
        f"{summary['pass']} passed, {summary['fail']} failed, {summary['skip']} skipped "
        f"in {summary['duration_ms']:.0f} ms "
        f"({summary['distinct_error_codes_verified']} distinct E0xxx codes verified)"
    )
    print("Tier breakdown:")
    for tier in TIERS:
        t = card["tiers"][tier]
        if t["total"] == 0:
            continue
        print(f"  {tier}: {t['pass']}/{t['total']} pass, {t['fail']} fail, {t['skip']} skip")
    if report.failed:
        print("\nFailures:", file=sys.stderr)
        for item in report.outcomes:
            if item.status == "fail":
                print(f"  FAIL [{item.tier}] {item.case_id}: {item.reason}", file=sys.stderr)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="conformance_check",
        description="Compiler-independent black-box conformance runner for Ril.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=None,
        help="Repository root (default: auto-detected).",
    )
    parser.add_argument(
        "--ril-bin",
        type=Path,
        default=None,
        help="Path to the Compiler-Under-Test executable (default: $RIL_BIN or target/debug/ril).",
    )
    parser.add_argument(
        "--profile",
        type=Path,
        default=None,
        help="Path to CUT capability profile TOML (default: conformance/profiles/rust-ril.toml).",
    )
    parser.add_argument(
        "--only",
        default="all",
        help=(
            "Comma-separated subsets: conformance, behavior, compile-fail, cases, "
            "suites, spec, doc, or all (default: all)."
        ),
    )
    parser.add_argument(
        "--max-tier",
        choices=TIERS,
        default=None,
        help="Run only cases up to and including this bootstrap tier (T0..T7).",
    )
    parser.add_argument(
        "--filter",
        default=None,
        help="Only run cases whose full ID contains this substring.",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=max(1, min(8, os.cpu_count() or 4)),
        help="Worker threads for parallel black-box invocations.",
    )
    parser.add_argument(
        "--opt-stack-promote",
        action="store_true",
        help="Enable --opt-stack-promote on check/run/build where supported.",
    )
    parser.add_argument(
        "--diff",
        type=Path,
        default=None,
        metavar="REF_BIN",
        help="Run differential equivalence against a reference compiler binary.",
    )
    parser.add_argument(
        "--ref-profile",
        type=Path,
        default=None,
        help="Optional capability profile for --diff reference compiler.",
    )
    parser.add_argument(
        "--scorecard",
        type=Path,
        default=None,
        help="Write machine-readable JSON scorecard to this path.",
    )
    parser.add_argument(
        "--horn-oracle",
        type=Path,
        default=None,
        help="Optional path to Lean horn-oracle executable for black-box cross-checking.",
    )
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    root = find_root(args.root or PROJECT)
    ril_bin = args.ril_bin or _default_ril_bin(root)
    if not ril_bin.is_file():
        print(f"error: compiler binary not found: {ril_bin}", file=sys.stderr)
        return 2

    profile_path = args.profile or (root / "conformance" / "profiles" / "rust-ril.toml")
    profile: CutProfile = load_profile(profile_path)

    only_raw = [part.strip() for part in args.only.split(",") if part.strip()]
    valid_parts = {
        "conformance",
        "behavior",
        "compile-fail",
        "cases",
        "suites",
        "spec",
        "doc",
        "all",
    }
    if not only_raw or any(p not in valid_parts for p in only_raw):
        print(f"error: --only must use {sorted(valid_parts)}", file=sys.stderr)
        return 2
    if "all" in only_raw:
        sections = {"behavior", "compile-fail", "cases", "suites", "spec", "doc"}
    else:
        sections = set()
        for part in only_raw:
            if part == "conformance":
                sections.update({"behavior", "compile-fail", "cases"})
            else:
                sections.add(part)

    report = run_conformance(
        root,
        ril_bin,
        profile,
        only=sections,
        max_tier=args.max_tier,
        filter_text=args.filter,
        jobs=args.jobs,
        stack_promote=args.opt_stack_promote,
    )
    _print_summary(report)

    exit_code = 1 if report.failed else 0
    payload: dict[str, object] = report.scorecard()

    if args.diff is not None:
        if not args.diff.is_file():
            print(f"error: reference compiler binary not found: {args.diff}", file=sys.stderr)
            return 2
        ref_profile = load_profile(args.ref_profile) if args.ref_profile else profile
        ref_report = run_conformance(
            root,
            args.diff,
            ref_profile,
            only=sections,
            max_tier=args.max_tier,
            filter_text=args.filter,
            jobs=args.jobs,
            stack_promote=args.opt_stack_promote,
        )
        diff = diff_reports(ref_report, report)
        payload["diff"] = diff.to_dict()
        print(
            f"\nDifferential vs {args.diff}: {diff.compared} compared, "
            f"{len(diff.mismatches)} mismatches ({diff.unsound_accepts} unsound accepts)"
        )
        for mismatch in diff.mismatches:
            print(
                f"  DIFF [{mismatch.category}] {mismatch.case_id}: {mismatch.detail}",
                file=sys.stderr,
            )
        if diff.mismatches:
            exit_code = 1

    if args.horn_oracle is not None:
        checked, oracle_failures = run_horn_oracle_crosscheck(
            root, ril_bin, args.horn_oracle, profile
        )
        payload["horn_oracle"] = {"checked": checked, "failures": oracle_failures}
        print(f"\nLean horn-oracle cross-check: {checked} checked, {len(oracle_failures)} failures")
        for failure in oracle_failures:
            print(f"  ORACLE FAIL: {failure}", file=sys.stderr)
        if oracle_failures:
            exit_code = 1

    if args.scorecard is not None:
        args.scorecard.parent.mkdir(parents=True, exist_ok=True)
        args.scorecard.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
