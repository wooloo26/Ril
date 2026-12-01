"""Unit tests for the compiler-independent black-box conformance runner."""

from __future__ import annotations

import json
from pathlib import Path

from conformance_check.cases import (
    discover_behavior_cases,
    discover_cases,
    load_case,
)
from conformance_check.profile import Capabilities, CutProfile, load_profile
from conformance_check.runner import (
    CaseOutcome,
    RunReport,
    diff_reports,
    parse_json_diagnostics,
)
from conformance_check.suite_parser import (
    Shield,
    discover_compile_fail_suites,
    parse_compile_fail_md,
    parse_doc_suite,
    parse_spec_suite,
    parse_suite,
)


def test_load_profiles_from_repo() -> None:
    root = Path(__file__).resolve().parents[2]
    rust_profile = load_profile(root / "conformance" / "profiles" / "rust-ril.toml")
    assert rust_profile.name == "rust-ril"
    assert rust_profile.capabilities.interfaces is True
    assert "aot" in rust_profile.capabilities.backends

    min_profile = load_profile(root / "conformance" / "profiles" / "bootstrap-minimal.toml")
    assert min_profile.name == "bootstrap-minimal"
    assert min_profile.capabilities.stages is False
    assert min_profile.capabilities.backends == ("aot",)


def test_shield_ignores_directives_inside_raw_strings() -> None:
    shield = Shield()
    assert shield.exposed()
    shield.scan('let raw = ##"\n')
    assert not shield.exposed()
    shield.scan("-- @case ignored compile-fail E0120\n")
    assert not shield.exposed()
    shield.scan('"# still inside\n')
    assert not shield.exposed()
    shield.scan('"##\n')
    assert shield.exposed()


def test_parse_real_self_check_suite() -> None:
    root = Path(__file__).resolve().parents[2]
    suite = parse_suite(root / "tests" / "self_check.ril")
    assert suite.name == "self_check"
    assert [c.case_id for c in suite.cases] == [
        "inherited_prelude",
        "raw_string_shields_directives",
        "virtual_files",
        "future_directives",
    ]
    future = suite.cases[3]
    assert future.mode == "compile-fail"
    assert future.expected_code == "E0104"
    assert future.primary == "E0104"
    assert future.forbidden == ["E0105", "E0120"]
    assert future.pkg.files[future.pkg.entry].data == bytes.fromhex("EF BB BF 6C 65 74 0A")


def test_parse_all_repo_suites_and_spec_and_doc() -> None:
    root = Path(__file__).resolve().parents[2]
    total_suite_cases = 0
    for suite_file in sorted((root / "tests").glob("*.ril")):
        parsed = parse_suite(suite_file)
        assert parsed.cases
        total_suite_cases += len(parsed.cases)
    assert total_suite_cases >= 1000

    spec_suite = parse_spec_suite(root / "doc" / "SPEC.md")
    assert len(spec_suite.cases) >= 90

    doc_suite = parse_doc_suite(
        Path("sample.ril"),
        source=(
            "-- Example\n"
            "-- ```ril\n"
            "-- let x = 1\n"
            "-- ```\n"
            "-- ```ril,ignore\n"
            "-- let bad = (\n"
            "-- ```\n"
        ),
    )
    assert doc_suite is not None
    assert len(doc_suite.cases) == 1


def test_parse_json_diagnostics_and_diff_reports() -> None:
    raw = (
        json.dumps(
            {
                "severity": "error",
                "code": "E0301",
                "message": "expected int, found bool",
                "primary": {"file": "pkg/a.ril", "line": 3, "column": 10},
            }
        )
        + "\nnon-json noise\n"
    )
    diags = parse_json_diagnostics(raw)
    assert len(diags) == 1
    assert diags[0].code == "E0301"
    assert diags[0].line == 3

    ref = RunReport(
        compiler_bin="ref",
        profile_name="rust-ril",
        outcomes=(
            CaseOutcome(
                case_id="c1",
                tier="T1",
                kind="compile-fail",
                status="pass",
                observed_codes=("E0301",),
                accepted=False,
            ),
            CaseOutcome(
                case_id="c2",
                tier="T1",
                kind="run-pass",
                status="pass",
                accepted=True,
                stdout_hex="6f6b0a",
                exit_code=0,
            ),
        ),
        duration_ms=10.0,
    )
    cut = RunReport(
        compiler_bin="cut",
        profile_name="bootstrap-minimal",
        outcomes=(
            CaseOutcome(
                case_id="c1",
                tier="T1",
                kind="compile-fail",
                status="fail",
                accepted=True,
            ),
            CaseOutcome(
                case_id="c2",
                tier="T1",
                kind="run-pass",
                status="pass",
                accepted=True,
                stdout_hex="6f6b0a",
                exit_code=0,
            ),
        ),
        duration_ms=12.0,
    )
    diff = diff_reports(ref, cut)
    assert diff.compared == 2
    assert diff.unsound_accepts == 1
    assert diff.mismatches[0].category == "unsound_accept"


def test_load_standalone_case_schema(tmp_path: Path) -> None:
    case_dir = tmp_path / "sample-case"
    case_dir.mkdir()
    manifest = case_dir / "case.toml"
    manifest.write_text(
        'id = "sample-case"\n'
        'tier = "T4"\n'
        'kind = "run-pass"\n'
        'entry = "src/main.ril"\n'
        'spec = ["effect-declarations-and-handlers"]\n'
        'features = ["defer"]\n'
        'expect_stdout = "ok\\n"\n',
        encoding="utf-8",
    )
    loaded = load_case(manifest)
    assert loaded.case_id == "sample-case"
    assert loaded.tier == "T4"
    assert loaded.expect_stdout == "ok\n"
    assert len(discover_cases(tmp_path)) == 1
    profile = CutProfile(name="p", capabilities=Capabilities(backends=("aot",)))
    assert profile.capabilities.has_backend("aot")


def test_discover_repo_behavior_and_compile_fail_buckets() -> None:
    root = Path(__file__).resolve().parents[2]
    behavior = discover_behavior_cases(root / "conformance" / "behavior")
    assert len(behavior) == 12
    assert any(c.case_id == "behavior/t2_memory_gc" and c.gc_stress for c in behavior)
    assert all(c.expect_stdout for c in behavior)

    cf_suites = discover_compile_fail_suites(root / "conformance" / "compile_fail")
    cf_cases = [case for suite in cf_suites for case in suite.cases]
    assert len(cf_cases) == 20
    assert all(c.mode == "compile-fail" and c.expected_code for c in cf_cases)
    assert all(c.markers for c in cf_cases)

    custom = parse_compile_fail_md(
        Path("sample.md"),
        source=(
            "# Sample\n\n"
            "## Case\n\n"
            "```ril\n"
            "-- @case demo compile-fail E0301 tier=T1\n"
            "-- @forbid E0120\n"
            "pub fn f() -> int {\n"
            "    true\n"
            "    -- ^ E0301\n"
            "}\n"
            "```\n"
        ),
    )
    assert len(custom.cases) == 1
    case = custom.cases[0]
    assert case.tier == "T1"
    assert case.forbidden == ["E0120"]
    assert case.markers == [(9, "E0301")]
