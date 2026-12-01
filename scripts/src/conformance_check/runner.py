"""Black-box execution, differential comparison, and scorecard engine for Ril CUTs."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from conformance_check.cases import (
    InspectExpectation,
    StandaloneCase,
    discover_behavior_cases,
    discover_cases,
)
from conformance_check.profile import TIERS, CutProfile
from conformance_check.suite_parser import (
    SuiteCase,
    discover_compile_fail_suites,
    discover_doc_suites,
    parse_spec_suite,
    parse_suite,
)

COMPILE_TIMEOUT_SECS = 20.0
RUN_TIMEOUT_SECS = 10.0


@dataclass(frozen=True)
class DiagRecord:
    severity: str
    code: str | None
    file: str | None
    line: int | None
    message: str


@dataclass(frozen=True)
class CaseOutcome:
    case_id: str
    tier: str
    kind: str
    status: str  # "pass" | "fail" | "skip"
    reason: str = ""
    observed_codes: tuple[str, ...] = ()
    accepted: bool | None = None
    stdout_hex: str | None = None
    exit_code: int | None = None
    duration_ms: float = 0.0

    def to_dict(self) -> dict[str, Any]:
        return {
            "case_id": self.case_id,
            "tier": self.tier,
            "kind": self.kind,
            "status": self.status,
            "reason": self.reason,
            "observed_codes": list(self.observed_codes),
            "accepted": self.accepted,
            "exit_code": self.exit_code,
            "duration_ms": round(self.duration_ms, 2),
        }


@dataclass(frozen=True)
class RunReport:
    compiler_bin: str
    profile_name: str
    outcomes: tuple[CaseOutcome, ...]
    duration_ms: float

    @property
    def passed(self) -> int:
        return sum(1 for o in self.outcomes if o.status == "pass")

    @property
    def failed(self) -> int:
        return sum(1 for o in self.outcomes if o.status == "fail")

    @property
    def skipped(self) -> int:
        return sum(1 for o in self.outcomes if o.status == "skip")

    def scorecard(self) -> dict[str, Any]:
        tiers: dict[str, dict[str, int]] = {}
        for tier in TIERS:
            tier_items = [o for o in self.outcomes if o.tier == tier]
            tiers[tier] = {
                "total": len(tier_items),
                "pass": sum(1 for o in tier_items if o.status == "pass"),
                "fail": sum(1 for o in tier_items if o.status == "fail"),
                "skip": sum(1 for o in tier_items if o.status == "skip"),
            }
        codes: set[str] = set()
        for outcome in self.outcomes:
            if outcome.status == "pass":
                codes.update(outcome.observed_codes)
        return {
            "compiler_bin": self.compiler_bin,
            "profile": self.profile_name,
            "summary": {
                "total": len(self.outcomes),
                "pass": self.passed,
                "fail": self.failed,
                "skip": self.skipped,
                "duration_ms": round(self.duration_ms, 2),
                "distinct_error_codes_verified": len(codes),
            },
            "tiers": tiers,
            "verified_codes": sorted(codes),
            "failures": [o.to_dict() for o in self.outcomes if o.status == "fail"],
        }


@dataclass(frozen=True)
class DiffMismatch:
    case_id: str
    tier: str
    category: str  # "unsound_accept" | "false_reject" | "code_mismatch" | "runtime_divergence"
    detail: str


@dataclass(frozen=True)
class DiffReport:
    ref_bin: str
    cut_bin: str
    compared: int
    mismatches: tuple[DiffMismatch, ...] = field(default_factory=tuple)

    @property
    def unsound_accepts(self) -> int:
        return sum(1 for m in self.mismatches if m.category == "unsound_accept")

    def to_dict(self) -> dict[str, Any]:
        return {
            "ref_bin": self.ref_bin,
            "cut_bin": self.cut_bin,
            "compared": self.compared,
            "mismatch_count": len(self.mismatches),
            "unsound_accepts": self.unsound_accepts,
            "mismatches": [
                {
                    "case_id": m.case_id,
                    "tier": m.tier,
                    "category": m.category,
                    "detail": m.detail,
                }
                for m in self.mismatches
            ],
        }


def parse_json_diagnostics(stdout: str) -> list[DiagRecord]:
    diags: list[DiagRecord] = []
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        if not line or not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if not isinstance(obj, dict):
            continue
        sev = obj.get("severity")
        if not isinstance(sev, str):
            continue
        code = obj.get("code")
        primary = obj.get("primary")
        file_name: str | None = None
        line_no: int | None = None
        if isinstance(primary, dict):
            f_val = primary.get("file")
            l_val = primary.get("line")
            if isinstance(f_val, str):
                file_name = f_val
            if isinstance(l_val, int):
                line_no = l_val
        msg = obj.get("message")
        diags.append(
            DiagRecord(
                severity=sev,
                code=code if isinstance(code, str) else None,
                file=file_name,
                line=line_no,
                message=msg if isinstance(msg, str) else "",
            )
        )
    return diags


def _run_subprocess(
    cmd: list[str],
    *,
    cwd: Path | None = None,
    env: dict[str, str] | None = None,
    timeout: float = COMPILE_TIMEOUT_SECS,
) -> subprocess.CompletedProcess[bytes]:
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)
    return subprocess.run(
        cmd,
        cwd=cwd,
        env=merged_env,
        stdin=subprocess.DEVNULL,
        capture_output=True,
        timeout=timeout,
        check=False,
    )


def _check_command(
    ril_bin: Path,
    profile: CutProfile,
    target: Path,
    *,
    unit: str | None,
    stage: str | None,
    stack_promote: bool = False,
) -> list[str]:
    cmd = [str(ril_bin), "check", "--message-format", "json"]
    if unit is not None:
        cmd.extend(["--unit", unit])
    if stage is not None and profile.capabilities.stages:
        cmd.extend(["--stage", stage])
    if stack_promote and profile.capabilities.stack_promote:
        cmd.append("--opt-stack-promote")
    cmd.append(str(target))
    return cmd


def _select_backends(
    profile: CutProfile,
    requested: tuple[str, ...] | None,
) -> list[str]:
    available = list(profile.capabilities.backends)
    if requested is None:
        return available
    return [b for b in requested if b in available]


def _execute_backend(
    ril_bin: Path,
    backend: str,
    target: Path,
    tmp_dir: Path,
    *,
    stack_promote: bool,
    gc_stress: bool,
) -> tuple[bool, subprocess.CompletedProcess[bytes] | None, str]:
    env: dict[str, str] = {}
    if gc_stress:
        env["RIL_GC_STRESS"] = "1"
    if backend == "aot":
        out_exe = tmp_dir / "conformance_out.bin"
        build_cmd = [str(ril_bin), "build", "-o", str(out_exe)]
        if stack_promote:
            build_cmd.append("--opt-stack-promote")
        build_cmd.append(str(target))
        try:
            built = _run_subprocess(build_cmd, env=env, timeout=COMPILE_TIMEOUT_SECS)
        except subprocess.TimeoutExpired:
            return False, None, "aot build timed out"
        if built.returncode != 0:
            err = built.stderr.decode("utf-8", errors="replace").strip()
            out = built.stdout.decode("utf-8", errors="replace").strip()
            return False, built, f"aot build failed (rc={built.returncode}): {err or out}"
        try:
            ran = _run_subprocess([str(out_exe)], env=env, timeout=RUN_TIMEOUT_SECS)
        except subprocess.TimeoutExpired:
            return False, None, "aot execution timed out"
        return True, ran, ""

    run_cmd = [str(ril_bin), "run"]
    if backend in ("jit", "aot"):
        run_cmd.extend(["--backend", backend])
    if stack_promote:
        run_cmd.append("--opt-stack-promote")
    run_cmd.append(str(target))
    try:
        ran = _run_subprocess(run_cmd, env=env, timeout=COMPILE_TIMEOUT_SECS)
    except subprocess.TimeoutExpired:
        return False, None, f"{backend} run timed out"
    return True, ran, ""


def _is_abort_status(returncode: int, stderr_text: str, profile: CutProfile) -> bool:
    if returncode < 0:
        return True
    if os.name == "nt" and returncode in (3, 0xC0000409, -1073740791):
        return True
    return bool(profile.compiled_abort_re().search(stderr_text))


def _verify_runtime_proc(
    mode: str,
    proc: subprocess.CompletedProcess[bytes],
    profile: CutProfile,
    *,
    expect_stdout: bytes | None,
    expect_exit: int,
    expect_panic: str | None,
) -> tuple[bool, str]:
    stderr_text = proc.stderr.decode("utf-8", errors="replace")
    if mode == "run-pass":
        if proc.returncode != expect_exit:
            err_tail = stderr_text.strip()
            return False, f"expected exit {expect_exit}, got {proc.returncode}; stderr={err_tail!r}"
        if expect_stdout is not None and proc.stdout != expect_stdout:
            return (
                False,
                f"stdout mismatch: expected {expect_stdout!r}, got {proc.stdout!r}",
            )
        return True, ""
    if mode == "run-panic":
        if proc.returncode == 0:
            return False, "expected panic non-zero exit, got exit 0"
        if _is_abort_status(proc.returncode, stderr_text, profile):
            return False, f"expected recoverable panic, got abort (rc={proc.returncode})"
        match = profile.compiled_panic_re().search(stderr_text)
        if match is None:
            return False, f"stderr did not match panic_stderr_regex: {stderr_text.strip()!r}"
        if expect_panic is not None and expect_panic not in stderr_text:
            return (
                False,
                f"expected panic message {expect_panic!r} in stderr {stderr_text.strip()!r}",
            )
        if expect_stdout is not None and proc.stdout != expect_stdout:
            return (
                False,
                f"panic stdout mismatch: expected {expect_stdout!r}, got {proc.stdout!r}",
            )
        return True, ""
    if mode == "run-abort":
        if proc.returncode == 0:
            return False, "expected abnormal abort, got exit 0"
        if not _is_abort_status(proc.returncode, stderr_text, profile):
            err_tail = stderr_text.strip()
            return (
                False,
                f"expected abort signal/marker, got rc={proc.returncode} stderr={err_tail!r}",
            )
        return True, ""
    return False, f"unsupported runtime mode {mode!r}"


def _verify_check_diagnostics(
    diags: list[DiagRecord],
    returncode: int,
    *,
    expect_pass: bool,
    expect_code: str | None,
    expect_primary: str | None,
    forbid_codes: tuple[str, ...],
    expect_line: int | None = None,
) -> tuple[bool, str, tuple[str, ...]]:
    errors = [d for d in diags if d.severity == "error"]
    error_codes = tuple(sorted({d.code for d in errors if d.code is not None}))
    if expect_pass:
        if returncode != 0 or errors:
            summary = ", ".join(f"{d.code}:{d.message}" for d in errors[:3])
            return (
                False,
                f"expected compile-pass, got rc={returncode} errors=[{summary}]",
                error_codes,
            )
        return True, "", error_codes

    if returncode == 0 or not errors:
        return False, f"expected compile-fail {expect_code}, but check passed", error_codes
    if expect_code is not None and expect_code not in error_codes:
        return (
            False,
            f"expected error code {expect_code}, got {list(error_codes)}",
            error_codes,
        )
    if expect_primary is not None and errors[0].code != expect_primary:
        return (
            False,
            f"expected primary error {expect_primary}, got {errors[0].code}",
            error_codes,
        )
    for forbidden in forbid_codes:
        if forbidden in error_codes:
            return False, f"forbidden error code {forbidden} emitted", error_codes
    if expect_line is not None and not any(
        d.code == expect_code and d.line == expect_line for d in errors
    ):
        found_lines = [d.line for d in errors if d.code == expect_code]
        return (
            False,
            f"expected {expect_code} on line {expect_line}, got lines {found_lines}",
            error_codes,
        )
    return True, "", error_codes


def run_standalone_case(
    case: StandaloneCase,
    ril_bin: Path,
    profile: CutProfile,
    *,
    stack_promote_override: bool = False,
) -> CaseOutcome:
    t0 = time.perf_counter()
    entry_path = case.directory / case.entry

    if case.kind == "interface-equiv":
        if not profile.capabilities.interfaces:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="skip",
                reason="profile does not advertise interfaces capability",
            )
        return _run_interface_equiv(case, ril_bin, profile, t0)

    if case.kind == "inspect-check":
        if not profile.capabilities.inspect:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="skip",
                reason="profile does not advertise inspect capability",
            )
        return _run_inspect_check(case, ril_bin, t0)

    if case.kind == "fmt-check":
        if not profile.capabilities.fmt:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="skip",
                reason="profile does not advertise fmt capability",
            )
        return _run_fmt_check(case, ril_bin, t0)

    if case.kind in ("compile-pass", "compile-fail"):
        cmd = _check_command(
            ril_bin,
            profile,
            entry_path,
            unit=case.unit,
            stage=case.stage,
            stack_promote=case.stack_promote or stack_promote_override,
        )
        try:
            proc = _run_subprocess(cmd)
        except subprocess.TimeoutExpired:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="fail",
                reason="check timed out",
                duration_ms=(time.perf_counter() - t0) * 1000.0,
            )
        diags = parse_json_diagnostics(proc.stdout.decode("utf-8", errors="replace"))
        ok, reason, codes = _verify_check_diagnostics(
            diags,
            proc.returncode,
            expect_pass=case.kind == "compile-pass",
            expect_code=case.expect_code,
            expect_primary=None,
            forbid_codes=case.forbid_codes,
            expect_line=case.expect_line,
        )
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.kind,
            status="pass" if ok else "fail",
            reason=reason,
            observed_codes=codes,
            accepted=proc.returncode == 0,
            exit_code=proc.returncode,
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )

    # Runtime cases
    backends = _select_backends(profile, case.backends)
    if not backends:
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.kind,
            status="skip",
            reason="no matching runtime backend in profile",
        )
    expect_stdout = case.expect_stdout.encode("utf-8") if case.expect_stdout is not None else None
    gc_stress = case.gc_stress and profile.capabilities.gc_stress
    stack_promote = (
        case.stack_promote or stack_promote_override
    ) and profile.capabilities.stack_promote
    last_stdout_hex: str | None = None
    last_exit: int | None = None
    with tempfile.TemporaryDirectory(prefix="ril_conf_") as td:
        tmp_dir = Path(td)
        for backend in backends:
            built_ok, run_proc, err = _execute_backend(
                ril_bin,
                backend,
                entry_path,
                tmp_dir,
                stack_promote=stack_promote,
                gc_stress=gc_stress,
            )
            if not built_ok or run_proc is None:
                return CaseOutcome(
                    case_id=case.full_id,
                    tier=case.tier,
                    kind=case.kind,
                    status="fail",
                    reason=f"[{backend}] {err}",
                    accepted=False,
                    duration_ms=(time.perf_counter() - t0) * 1000.0,
                )
            ok, reason = _verify_runtime_proc(
                case.kind,
                run_proc,
                profile,
                expect_stdout=expect_stdout,
                expect_exit=case.expect_exit,
                expect_panic=case.expect_panic,
            )
            last_stdout_hex = run_proc.stdout.hex()
            last_exit = run_proc.returncode
            if not ok:
                return CaseOutcome(
                    case_id=case.full_id,
                    tier=case.tier,
                    kind=case.kind,
                    status="fail",
                    reason=f"[{backend}] {reason}",
                    accepted=True,
                    stdout_hex=last_stdout_hex,
                    exit_code=last_exit,
                    duration_ms=(time.perf_counter() - t0) * 1000.0,
                )
    return CaseOutcome(
        case_id=case.full_id,
        tier=case.tier,
        kind=case.kind,
        status="pass",
        accepted=True,
        stdout_hex=last_stdout_hex,
        exit_code=last_exit,
        duration_ms=(time.perf_counter() - t0) * 1000.0,
    )


def _run_interface_equiv(
    case: StandaloneCase,
    ril_bin: Path,
    profile: CutProfile,
    t0: float,
) -> CaseOutcome:
    assert case.consumer_entry is not None
    with tempfile.TemporaryDirectory(prefix="ril_iface_") as td:
        work = Path(td) / case.case_id
        shutil.copytree(case.directory, work)
        consumer_path = work / case.consumer_entry

        # 1. Verify consumer against source provider.
        src_cmd = _check_command(
            ril_bin,
            profile,
            consumer_path,
            unit=case.consumer_unit,
            stage=case.stage,
        )
        src_proc = _run_subprocess(src_cmd)
        src_diags = parse_json_diagnostics(src_proc.stdout.decode("utf-8", errors="replace"))
        src_expect_pass = case.consumer_kind != "compile-fail"
        ok, reason, src_codes = _verify_check_diagnostics(
            src_diags,
            src_proc.returncode,
            expect_pass=src_expect_pass,
            expect_code=case.expect_code,
            expect_primary=None,
            forbid_codes=case.forbid_codes,
            expect_line=case.expect_line,
        )
        if not ok:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="fail",
                reason=f"[source-provider] {reason}",
                observed_codes=src_codes,
                accepted=src_proc.returncode == 0,
                duration_ms=(time.perf_counter() - t0) * 1000.0,
            )

        # If consumer_kind is run-pass, also execute against source provider.
        last_stdout_hex: str | None = None
        if case.consumer_kind == "run-pass":
            backends = _select_backends(profile, case.backends)
            expect_stdout = (
                case.expect_stdout.encode("utf-8") if case.expect_stdout is not None else None
            )
            for backend in backends:
                built_ok, rproc, err = _execute_backend(
                    ril_bin,
                    backend,
                    consumer_path,
                    Path(td),
                    stack_promote=False,
                    gc_stress=case.gc_stress and profile.capabilities.gc_stress,
                )
                if not built_ok or rproc is None:
                    return CaseOutcome(
                        case_id=case.full_id,
                        tier=case.tier,
                        kind=case.kind,
                        status="fail",
                        reason=f"[source-run/{backend}] {err}",
                        duration_ms=(time.perf_counter() - t0) * 1000.0,
                    )
                rok, rreason = _verify_runtime_proc(
                    "run-pass",
                    rproc,
                    profile,
                    expect_stdout=expect_stdout,
                    expect_exit=case.expect_exit,
                    expect_panic=None,
                )
                last_stdout_hex = rproc.stdout.hex()
                if not rok:
                    return CaseOutcome(
                        case_id=case.full_id,
                        tier=case.tier,
                        kind=case.kind,
                        status="fail",
                        reason=f"[source-run/{backend}] {rreason}",
                        duration_ms=(time.perf_counter() - t0) * 1000.0,
                    )

        # 2. Emit .rili for each provider module and remove its .ril source.
        for rel_mod in case.provider_modules:
            src_file = work / rel_mod
            rili_file = src_file.with_suffix(".rili")
            emit_cmd = [
                str(ril_bin),
                "check",
                "--unit",
                "lib",
                "--message-format",
                "json",
                "--emit-interface",
                str(rili_file),
                str(src_file),
            ]
            emit_proc = _run_subprocess(emit_cmd)
            if emit_proc.returncode != 0 or not rili_file.exists():
                return CaseOutcome(
                    case_id=case.full_id,
                    tier=case.tier,
                    kind=case.kind,
                    status="fail",
                    reason=(
                        f"failed to emit .rili for {rel_mod} (rc={emit_proc.returncode}): "
                        f"{emit_proc.stdout.decode('utf-8', errors='replace').strip()}"
                    ),
                    duration_ms=(time.perf_counter() - t0) * 1000.0,
                )
        for rel_mod in case.provider_modules:
            (work / rel_mod).unlink()

        # 3. Re-verify consumer against .rili alone.
        rili_proc = _run_subprocess(src_cmd)
        rili_diags = parse_json_diagnostics(rili_proc.stdout.decode("utf-8", errors="replace"))
        ok2, reason2, rili_codes = _verify_check_diagnostics(
            rili_diags,
            rili_proc.returncode,
            expect_pass=src_expect_pass,
            expect_code=case.expect_code,
            expect_primary=None,
            forbid_codes=case.forbid_codes,
            expect_line=case.expect_line,
        )
        if not ok2:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="fail",
                reason=f"[rili-only] {reason2}",
                observed_codes=rili_codes,
                accepted=rili_proc.returncode == 0,
                duration_ms=(time.perf_counter() - t0) * 1000.0,
            )
        if src_codes != rili_codes:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="fail",
                reason=f"source vs .rili code mismatch: source={src_codes}, rili={rili_codes}",
                observed_codes=rili_codes,
                accepted=rili_proc.returncode == 0,
                duration_ms=(time.perf_counter() - t0) * 1000.0,
            )
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.kind,
            status="pass",
            observed_codes=rili_codes,
            accepted=rili_proc.returncode == 0,
            stdout_hex=last_stdout_hex,
            exit_code=rili_proc.returncode,
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )


def _check_inspect_symbol(
    expect: InspectExpectation,
    symbols: dict[str, dict[str, Any]],
) -> str | None:
    sym = symbols.get(expect.symbol)
    if sym is None:
        return f"inspect missing symbol {expect.symbol!r}"
    for attr in ("pure", "total", "may_panic", "may_abort", "may_diverge"):
        wanted = getattr(expect, attr)
        if wanted is not None:
            raw = sym.get(attr)
            actual = bool(raw)
            if actual != wanted:
                return f"symbol {expect.symbol!r}.{attr}: expected {wanted}, got {raw!r}"
    return None


def _run_inspect_check(case: StandaloneCase, ril_bin: Path, t0: float) -> CaseOutcome:
    entry_path = case.directory / case.entry
    cmd = [str(ril_bin), "inspect", "--fail-on-error"]
    if case.unit is not None:
        cmd.extend(["--unit", case.unit])
    cmd.append(str(entry_path))
    proc = _run_subprocess(cmd)
    if proc.returncode != 0:
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.kind,
            status="fail",
            reason=f"inspect failed (rc={proc.returncode})",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )
    try:
        payload = json.loads(proc.stdout.decode("utf-8"))
    except json.JSONDecodeError as exc:
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.kind,
            status="fail",
            reason=f"invalid inspect JSON: {exc}",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )
    symbols: dict[str, dict[str, Any]] = {}
    for item in payload.get("symbols", []):
        if isinstance(item, dict):
            sym_name = item.get("sym") or item.get("name")
            if isinstance(sym_name, str):
                symbols[sym_name] = item
    for expect in case.inspect_checks:
        err = _check_inspect_symbol(expect, symbols)
        if err is not None:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.kind,
                status="fail",
                reason=err,
                duration_ms=(time.perf_counter() - t0) * 1000.0,
            )
    return CaseOutcome(
        case_id=case.full_id,
        tier=case.tier,
        kind=case.kind,
        status="pass",
        accepted=True,
        exit_code=0,
        duration_ms=(time.perf_counter() - t0) * 1000.0,
    )


def _run_fmt_check(case: StandaloneCase, ril_bin: Path, t0: float) -> CaseOutcome:
    entry_path = case.directory / case.entry
    proc = _run_subprocess([str(ril_bin), "fmt", "--check", str(entry_path)])
    if proc.returncode != 0:
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.kind,
            status="fail",
            reason=f"fmt --check failed (rc={proc.returncode})",
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )
    return CaseOutcome(
        case_id=case.full_id,
        tier=case.tier,
        kind=case.kind,
        status="pass",
        accepted=True,
        exit_code=0,
        duration_ms=(time.perf_counter() - t0) * 1000.0,
    )


def _suite_skip_reason(case: SuiteCase, profile: CutProfile) -> str | None:
    if case.mode in ("compat-pass", "compat-fail"):
        return "compat-pass/fail has no black-box CLI subcommand"
    if case.pkg.budget is not None and not profile.capabilities.budget:
        return "requires budget capability"
    if any(p.startswith("ril/") for p in case.pkg.files):
        return "virtual ril/* stdlib override is white-box only"
    if case.signatures:
        return "@expect-sig requires internal signature dump"
    if case.stage != "run" and case.stage != "access" and not profile.capabilities.stages:
        return f"stage={case.stage} requires stages capability"
    return None


def _map_diag_to_suite_line(
    case: SuiteCase,
    diag: DiagRecord,
    tmp_dir: Path,
) -> int | None:
    line_idx = 1 if diag.line is None or diag.line <= 0 else diag.line
    if diag.file is not None:
        norm = diag.file.replace("\\", "/")
        prefix = str(tmp_dir).replace("\\", "/").rstrip("/") + "/"
        if norm.startswith(prefix):
            norm = norm[len(prefix) :]
        vf = case.pkg.files.get(norm)
        if vf is not None and 1 <= line_idx <= len(vf.suite_lines):
            return vf.suite_lines[line_idx - 1]
    vf_entry = case.pkg.files.get(case.pkg.entry)
    if vf_entry is not None and 1 <= line_idx <= len(vf_entry.suite_lines):
        return vf_entry.suite_lines[line_idx - 1]
    return diag.line


def run_suite_case(
    case: SuiteCase,
    ril_bin: Path,
    profile: CutProfile,
    *,
    stack_promote: bool = False,
) -> CaseOutcome:
    t0 = time.perf_counter()
    skip_reason = _suite_skip_reason(case, profile)
    if skip_reason is not None:
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.mode,
            status="skip",
            reason=skip_reason,
        )

    with tempfile.TemporaryDirectory(prefix="ril_suite_") as td:
        tmp_dir = Path(td)
        for vpath, vf in case.pkg.files.items():
            disk = tmp_dir / vpath
            disk.parent.mkdir(parents=True, exist_ok=True)
            disk.write_bytes(bytes(vf.data))
        entry_path = tmp_dir / case.pkg.entry

        if case.mode in ("compile-pass", "compile-fail"):
            cmd = _check_command(
                ril_bin,
                profile,
                entry_path,
                unit=case.pkg.unit,
                stage=case.stage,
                stack_promote=stack_promote,
            )
            try:
                proc = _run_subprocess(cmd)
            except subprocess.TimeoutExpired:
                return CaseOutcome(
                    case_id=case.full_id,
                    tier=case.tier,
                    kind=case.mode,
                    status="fail",
                    reason="check timed out",
                    duration_ms=(time.perf_counter() - t0) * 1000.0,
                )
            diags = parse_json_diagnostics(proc.stdout.decode("utf-8", errors="replace"))
            ok, reason, codes = _verify_check_diagnostics(
                diags,
                proc.returncode,
                expect_pass=case.mode == "compile-pass",
                expect_code=case.expected_code,
                expect_primary=case.primary,
                forbid_codes=tuple(case.forbidden),
            )
            if ok and case.markers:
                errors = [d for d in diags if d.severity == "error"]
                mapped = {(d.code, _map_diag_to_suite_line(case, d, tmp_dir)) for d in errors}
                for marker_line, marker_code in case.markers:
                    if (marker_code, marker_line) not in mapped:
                        ok = False
                        reason = (
                            f"marker mismatch: expected {marker_code} on suite line {marker_line}, "
                            f"got {sorted((c or '', ln or 0) for c, ln in mapped)}"
                        )
                        break
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.mode,
                status="pass" if ok else "fail",
                reason=reason,
                observed_codes=codes,
                accepted=proc.returncode == 0,
                exit_code=proc.returncode,
                duration_ms=(time.perf_counter() - t0) * 1000.0,
            )

        # Runtime suite case
        req_backends: tuple[str, ...] | None = (
            ("jit", "aot") if case.backend == "both" else (case.backend,)
        )
        backends = _select_backends(profile, req_backends)
        if not backends:
            return CaseOutcome(
                case_id=case.full_id,
                tier=case.tier,
                kind=case.mode,
                status="skip",
                reason=f"backend={case.backend} not enabled in profile",
            )
        last_stdout_hex: str | None = None
        last_exit: int | None = None
        for backend in backends:
            built_ok, run_proc, err = _execute_backend(
                ril_bin,
                backend,
                entry_path,
                tmp_dir,
                stack_promote=stack_promote and profile.capabilities.stack_promote,
                gc_stress=False,
            )
            if not built_ok or run_proc is None:
                return CaseOutcome(
                    case_id=case.full_id,
                    tier=case.tier,
                    kind=case.mode,
                    status="fail",
                    reason=f"[{backend}] {err}",
                    accepted=False,
                    duration_ms=(time.perf_counter() - t0) * 1000.0,
                )
            ok, reason = _verify_runtime_proc(
                case.mode,
                run_proc,
                profile,
                expect_stdout=case.expect_stdout,
                expect_exit=case.expect_exit if case.expect_exit is not None else 0,
                expect_panic=case.panic_message,
            )
            last_stdout_hex = run_proc.stdout.hex()
            last_exit = run_proc.returncode
            if not ok:
                return CaseOutcome(
                    case_id=case.full_id,
                    tier=case.tier,
                    kind=case.mode,
                    status="fail",
                    reason=f"[{backend}] {reason}",
                    accepted=True,
                    stdout_hex=last_stdout_hex,
                    exit_code=last_exit,
                    duration_ms=(time.perf_counter() - t0) * 1000.0,
                )
        return CaseOutcome(
            case_id=case.full_id,
            tier=case.tier,
            kind=case.mode,
            status="pass",
            accepted=True,
            stdout_hex=last_stdout_hex,
            exit_code=last_exit,
            duration_ms=(time.perf_counter() - t0) * 1000.0,
        )


def run_conformance(
    repo_root: Path,
    ril_bin: Path,
    profile: CutProfile,
    *,
    only: set[str] | None = None,
    max_tier: str | None = None,
    filter_text: str | None = None,
    jobs: int = 4,
    stack_promote: bool = False,
) -> RunReport:
    t0 = time.perf_counter()
    sections = only or {"behavior", "compile-fail", "cases", "suites", "spec", "doc"}
    allowed_tiers: set[str] | None = None
    if max_tier is not None:
        cutoff = TIERS.index(max_tier)
        allowed_tiers = set(TIERS[: cutoff + 1])

    standalone_cases: list[StandaloneCase] = []
    if "behavior" in sections:
        standalone_cases.extend(discover_behavior_cases(repo_root / "conformance" / "behavior"))
    if "cases" in sections:
        standalone_cases.extend(discover_cases(repo_root / "conformance" / "cases"))

    suite_cases: list[SuiteCase] = []
    if "compile-fail" in sections:
        for parsed in discover_compile_fail_suites(repo_root / "conformance" / "compile_fail"):
            suite_cases.extend(parsed.cases)
    if "suites" in sections:
        tests_dir = repo_root / "tests"
        if tests_dir.is_dir():
            for path in sorted(tests_dir.glob("*.ril")):
                suite_cases.extend(parse_suite(path).cases)
    if "spec" in sections:
        spec_md = repo_root / "doc" / "SPEC.md"
        if spec_md.is_file():
            suite_cases.extend(parse_spec_suite(spec_md, stage="access").cases)
    if "doc" in sections:
        std_dir = repo_root / "std"
        if std_dir.is_dir():
            for parsed in discover_doc_suites(std_dir, stage="access"):
                suite_cases.extend(parsed.cases)

    if allowed_tiers is not None:
        standalone_cases = [c for c in standalone_cases if c.tier in allowed_tiers]
        suite_cases = [c for c in suite_cases if c.tier in allowed_tiers]
    if filter_text:
        standalone_cases = [c for c in standalone_cases if filter_text in c.full_id]
        suite_cases = [c for c in suite_cases if filter_text in c.full_id]

    outcomes: list[CaseOutcome] = []
    max_workers = max(1, jobs)
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        f_standalone = [
            pool.submit(
                run_standalone_case,
                case,
                ril_bin,
                profile,
                stack_promote_override=stack_promote,
            )
            for case in standalone_cases
        ]
        f_suites = [
            pool.submit(
                run_suite_case,
                case,
                ril_bin,
                profile,
                stack_promote=stack_promote,
            )
            for case in suite_cases
        ]
        for fut in f_standalone:
            outcomes.append(fut.result())
        for fut in f_suites:
            outcomes.append(fut.result())

    outcomes.sort(key=lambda o: (TIERS.index(o.tier), o.case_id))
    return RunReport(
        compiler_bin=str(ril_bin),
        profile_name=profile.name,
        outcomes=tuple(outcomes),
        duration_ms=(time.perf_counter() - t0) * 1000.0,
    )


def diff_reports(ref: RunReport, cut: RunReport) -> DiffReport:
    ref_map = {o.case_id: o for o in ref.outcomes}
    cut_map = {o.case_id: o for o in cut.outcomes}
    mismatches: list[DiffMismatch] = []
    compared = 0
    for case_id in sorted(ref_map.keys() & cut_map.keys()):
        ro = ref_map[case_id]
        co = cut_map[case_id]
        if ro.status == "skip" or co.status == "skip":
            continue
        compared += 1
        if ro.accepted is False and co.accepted is True:
            mismatches.append(
                DiffMismatch(
                    case_id=case_id,
                    tier=ro.tier,
                    category="unsound_accept",
                    detail=f"REF rejected with {ro.observed_codes}, CUT accepted",
                )
            )
            continue
        if ro.accepted is True and co.accepted is False:
            mismatches.append(
                DiffMismatch(
                    case_id=case_id,
                    tier=ro.tier,
                    category="false_reject",
                    detail=f"REF accepted, CUT rejected ({co.reason or co.observed_codes})",
                )
            )
            continue
        if ro.accepted is False and co.accepted is False:
            if ro.observed_codes and not (set(ro.observed_codes) & set(co.observed_codes)):
                mismatches.append(
                    DiffMismatch(
                        case_id=case_id,
                        tier=ro.tier,
                        category="code_mismatch",
                        detail=f"REF codes={ro.observed_codes}, CUT codes={co.observed_codes}",
                    )
                )
            continue
        if ro.stdout_hex != co.stdout_hex or ro.exit_code != co.exit_code:
            mismatches.append(
                DiffMismatch(
                    case_id=case_id,
                    tier=ro.tier,
                    category="runtime_divergence",
                    detail=(
                        f"REF exit={ro.exit_code} stdout_len={len(ro.stdout_hex or '') // 2}, "
                        f"CUT exit={co.exit_code} stdout_len={len(co.stdout_hex or '') // 2}"
                    ),
                )
            )
    return DiffReport(
        ref_bin=ref.compiler_bin,
        cut_bin=cut.compiler_bin,
        compared=compared,
        mismatches=tuple(mismatches),
    )


HORN_NAMED_ENDPOINTS: tuple[str, ...] = (
    "access-ledger",
    "call-entry",
    "graph",
    "cleanup-composition",
    "summary-reuse",
    "recursive-storage",
    "call-authority",
    "call-obligations",
    "summary-signatures",
    "ctl-linearity",
    "result-patterns",
    "boundary",
    "draft-roots",
    "provenance",
    "scoped",
    "visibility",
)


def run_horn_oracle_crosscheck(
    repo_root: Path,
    ril_bin: Path,
    oracle_bin: Path,
    profile: CutProfile,
) -> tuple[int, list[str]]:
    """Cross-checks black-box `tests/*.ril` verdicts against Lean `horn-oracle` named endpoints."""
    tests_dir = repo_root / "tests"
    by_id: dict[str, SuiteCase] = {}
    for path in sorted(tests_dir.glob("*.ril")):
        for case in parse_suite(path).cases:
            by_id.setdefault(case.case_id, case)

    checked = 0
    failures: list[str] = []
    for endpoint in HORN_NAMED_ENDPOINTS:
        proc = _run_subprocess([str(oracle_bin), endpoint], timeout=COMPILE_TIMEOUT_SECS)
        if proc.returncode != 0:
            failures.append(f"horn-oracle {endpoint} failed (rc={proc.returncode})")
            continue
        try:
            payload = json.loads(proc.stdout.decode("utf-8"))
        except json.JSONDecodeError as exc:
            failures.append(f"horn-oracle {endpoint} invalid JSON: {exc}")
            continue
        entries = payload if isinstance(payload, list) else payload.get("cases", [])
        if not isinstance(entries, list):
            continue
        for entry in entries:
            if not isinstance(entry, dict):
                continue
            cid = entry.get("case") or entry.get("id") or entry.get("name")
            expected_ok = entry.get("ok")
            if not isinstance(cid, str) or not isinstance(expected_ok, bool):
                continue
            found_case = by_id.get(cid)
            if found_case is None:
                continue
            outcome = run_suite_case(found_case, ril_bin, profile)
            if outcome.status == "skip":
                continue
            checked += 1
            if outcome.accepted != expected_ok:
                failures.append(
                    f"[{endpoint}] {cid}: oracle expects ok={expected_ok}, "
                    f"CUT accepted={outcome.accepted} ({outcome.reason})"
                )
    return checked, failures
