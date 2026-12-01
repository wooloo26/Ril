"""Discovery and schema validation for standalone `conformance/cases/*/case.toml`."""

from __future__ import annotations

import tomllib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from conformance_check.profile import TIERS

VALID_KINDS = frozenset(
    {
        "compile-pass",
        "compile-fail",
        "run-pass",
        "run-panic",
        "run-abort",
        "interface-equiv",
        "inspect-check",
        "fmt-check",
    }
)


@dataclass(frozen=True)
class InspectExpectation:
    symbol: str
    pure: bool | None = None
    total: bool | None = None
    may_panic: bool | None = None
    may_abort: bool | None = None
    may_diverge: bool | None = None


@dataclass(frozen=True)
class StandaloneCase:
    case_id: str
    directory: Path
    tier: str
    kind: str
    entry: str
    unit: str | None = None
    stage: str | None = None
    spec: tuple[str, ...] = ()
    features: tuple[str, ...] = ()
    expect_code: str | None = None
    expect_line: int | None = None
    forbid_codes: tuple[str, ...] = ()
    expect_stdout: str | None = None
    expect_exit: int = 0
    expect_panic: str | None = None
    backends: tuple[str, ...] | None = None
    gc_stress: bool = False
    stack_promote: bool = False
    # For `interface-equiv`:
    provider_modules: tuple[str, ...] = ()
    consumer_entry: str | None = None
    consumer_unit: str = "lib"
    consumer_kind: str = "compile-pass"
    # For `inspect-check`:
    inspect_checks: tuple[InspectExpectation, ...] = field(default_factory=tuple)

    @property
    def full_id(self) -> str:
        return f"conformance::{self.case_id}"


def _str_list(raw: dict[str, Any], key: str, path: Path) -> tuple[str, ...]:
    value = raw.get(key, [])
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        raise ValueError(f"{path}: {key!r} must be a list of strings")
    return tuple(value)


def _opt_str(raw: dict[str, Any], key: str, path: Path) -> str | None:
    value = raw.get(key)
    if value is not None and not isinstance(value, str):
        raise ValueError(f"{path}: {key!r} must be a string")
    return value


def _opt_bool(raw: dict[str, Any], key: str, path: Path) -> bool | None:
    value = raw.get(key)
    if value is not None and not isinstance(value, bool):
        raise ValueError(f"{path}: {key!r} must be a boolean")
    return value


def load_case(manifest_path: Path) -> StandaloneCase:
    raw = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
    case_id = raw.get("id")
    if not isinstance(case_id, str) or not case_id.strip():
        raise ValueError(f"{manifest_path}: missing non-empty string 'id'")
    tier = raw.get("tier")
    if not isinstance(tier, str) or tier not in TIERS:
        raise ValueError(f"{manifest_path}: 'tier' must be one of {TIERS}")
    kind = raw.get("kind")
    if not isinstance(kind, str) or kind not in VALID_KINDS:
        raise ValueError(f"{manifest_path}: 'kind' must be one of {sorted(VALID_KINDS)}")
    entry = raw.get("entry", "src/main.ril")
    if not isinstance(entry, str) or not entry:
        raise ValueError(f"{manifest_path}: 'entry' must be a non-empty string")

    expect_line = raw.get("expect_line")
    if expect_line is not None and not isinstance(expect_line, int):
        raise ValueError(f"{manifest_path}: 'expect_line' must be an integer")
    expect_exit = raw.get("expect_exit", 0)
    if not isinstance(expect_exit, int):
        raise ValueError(f"{manifest_path}: 'expect_exit' must be an integer")

    backends_raw = raw.get("backends")
    backends: tuple[str, ...] | None = None
    if backends_raw is not None:
        if not isinstance(backends_raw, list) or not all(isinstance(b, str) for b in backends_raw):
            raise ValueError(f"{manifest_path}: 'backends' must be a list of strings")
        backends = tuple(backends_raw)

    inspect_raw = raw.get("inspect", [])
    if not isinstance(inspect_raw, list):
        raise ValueError(f"{manifest_path}: 'inspect' must be a list of tables")
    inspect_checks: list[InspectExpectation] = []
    for item in inspect_raw:
        if not isinstance(item, dict) or not isinstance(item.get("symbol"), str):
            raise ValueError(f"{manifest_path}: each [[inspect]] entry requires string 'symbol'")
        inspect_checks.append(
            InspectExpectation(
                symbol=item["symbol"],
                pure=_opt_bool(item, "pure", manifest_path),
                total=_opt_bool(item, "total", manifest_path),
                may_panic=_opt_bool(item, "may_panic", manifest_path),
                may_abort=_opt_bool(item, "may_abort", manifest_path),
                may_diverge=_opt_bool(item, "may_diverge", manifest_path),
            )
        )

    consumer_kind = raw.get("consumer_kind", "compile-pass")
    if not isinstance(consumer_kind, str) or consumer_kind not in (
        "compile-pass",
        "compile-fail",
        "run-pass",
    ):
        raise ValueError(
            f"{manifest_path}: 'consumer_kind' must be compile-pass, compile-fail, or run-pass"
        )
    consumer_unit = raw.get("consumer_unit", "lib")
    if not isinstance(consumer_unit, str) or consumer_unit not in ("bin", "lib", "snippet"):
        raise ValueError(f"{manifest_path}: 'consumer_unit' must be bin, lib, or snippet")

    case = StandaloneCase(
        case_id=case_id,
        directory=manifest_path.parent,
        tier=tier,
        kind=kind,
        entry=entry,
        unit=_opt_str(raw, "unit", manifest_path),
        stage=_opt_str(raw, "stage", manifest_path),
        spec=_str_list(raw, "spec", manifest_path),
        features=_str_list(raw, "features", manifest_path),
        expect_code=_opt_str(raw, "expect_code", manifest_path),
        expect_line=expect_line,
        forbid_codes=_str_list(raw, "forbid_codes", manifest_path),
        expect_stdout=_opt_str(raw, "expect_stdout", manifest_path),
        expect_exit=expect_exit,
        expect_panic=_opt_str(raw, "expect_panic", manifest_path),
        backends=backends,
        gc_stress=bool(raw.get("gc_stress", False)),
        stack_promote=bool(raw.get("stack_promote", False)),
        provider_modules=_str_list(raw, "provider_modules", manifest_path),
        consumer_entry=_opt_str(raw, "consumer_entry", manifest_path),
        consumer_unit=consumer_unit,
        consumer_kind=consumer_kind,
        inspect_checks=tuple(inspect_checks),
    )
    if case.kind == "compile-fail" and not case.expect_code:
        raise ValueError(f"{manifest_path}: compile-fail requires 'expect_code'")
    if case.kind == "interface-equiv":
        if not case.provider_modules or not case.consumer_entry:
            raise ValueError(
                f"{manifest_path}: interface-equiv requires 'provider_modules' and 'consumer_entry'"
            )
        if case.consumer_kind == "compile-fail" and not case.expect_code:
            raise ValueError(
                f"{manifest_path}: interface-equiv compile-fail requires 'expect_code'"
            )
    return case


def discover_cases(cases_root: Path) -> list[StandaloneCase]:
    if not cases_root.is_dir():
        return []
    cases: list[StandaloneCase] = []
    seen: set[str] = set()
    for manifest in sorted(cases_root.glob("*/case.toml")):
        case = load_case(manifest)
        if case.case_id in seen:
            raise ValueError(f"duplicate conformance case id {case.case_id!r}")
        seen.add(case.case_id)
        cases.append(case)
    return cases


def _unquote_header(text: str) -> str:
    if len(text) >= 2 and text.startswith('"') and text.endswith('"'):
        return text[1:-1]
    return text


def load_behavior_case(path: Path) -> StandaloneCase:
    """Loads a directly runnable standalone `.ril` behavior suite via `-- @` header comments."""
    tier: str | None = None
    gc_stress = False
    expect_exit = 0
    spec_anchors: list[str] = []
    stdout_lines: list[str] = []

    for line_no, raw_line in enumerate(path.read_text(encoding="utf-8").splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        if not raw_line.startswith("-- @"):
            if stripped.startswith("--"):
                continue
            break
        rest = raw_line[4:].strip()
        parts = rest.split(None, 1)
        key = parts[0]
        val = parts[1].strip() if len(parts) > 1 else ""
        if key == "tier":
            if val not in TIERS:
                raise ValueError(f"{path}:{line_no}: invalid @tier {val!r}")
            tier = val
        elif key == "gc-stress" and not val:
            gc_stress = True
        elif key == "spec":
            spec_anchors.extend(item.strip() for item in val.split(",") if item.strip())
        elif key == "expect-stdout":
            stdout_lines.append(_unquote_header(val))
        elif key == "expect-exit":
            expect_exit = int(val)
        else:
            raise ValueError(f"{path}:{line_no}: unknown behavior header directive @{key}")

    if tier is None:
        raise ValueError(f"{path}: missing required '-- @tier T0..T7' header")
    expect_stdout = ("\n".join(stdout_lines) + "\n") if stdout_lines else None
    return StandaloneCase(
        case_id=f"behavior/{path.stem}",
        directory=path.parent,
        tier=tier,
        kind="run-pass",
        entry=path.name,
        spec=tuple(spec_anchors),
        expect_stdout=expect_stdout,
        expect_exit=expect_exit,
        gc_stress=gc_stress,
    )


def discover_behavior_cases(behavior_root: Path) -> list[StandaloneCase]:
    if not behavior_root.is_dir():
        return []
    return [load_behavior_case(path) for path in sorted(behavior_root.glob("*.ril"))]
