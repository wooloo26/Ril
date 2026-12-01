"""Compiler-Under-Test (CUT) capability profiles."""

from __future__ import annotations

import re
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

TIERS: tuple[str, ...] = ("T0", "T1", "T2", "T3", "T4", "T5", "T6", "T7")
DEFAULT_PANIC_REGEX = r"(?:\[RIL_RT_PANIC\]\s*|panic:\s*)(.*)"
DEFAULT_ABORT_REGEX = r"(?:\[RIL_RT_ABORT:[^\]]+\]|abort)"


@dataclass(frozen=True)
class Capabilities:
    stages: bool = True
    backends: tuple[str, ...] = ("jit", "aot")
    interfaces: bool = True
    inspect: bool = True
    fmt: bool = True
    lint: bool = True
    stack_promote: bool = True
    horn_ir: bool = True
    budget: bool = False
    gc_stress: bool = True

    def has_backend(self, name: str) -> bool:
        return name in self.backends


@dataclass(frozen=True)
class CutProfile:
    name: str
    panic_stderr_regex: str = DEFAULT_PANIC_REGEX
    abort_stderr_regex: str = DEFAULT_ABORT_REGEX
    capabilities: Capabilities = Capabilities()

    def compiled_panic_re(self) -> re.Pattern[str]:
        return re.compile(self.panic_stderr_regex)

    def compiled_abort_re(self) -> re.Pattern[str]:
        return re.compile(self.abort_stderr_regex, re.IGNORECASE)


def _as_bool(table: dict[str, Any], key: str, default: bool) -> bool:
    val = table.get(key, default)
    if not isinstance(val, bool):
        raise ValueError(f"profile capability {key!r} must be a boolean")
    return val


def load_profile(path: Path) -> CutProfile:
    raw = tomllib.loads(path.read_text(encoding="utf-8"))
    name = raw.get("name")
    if not isinstance(name, str) or not name.strip():
        raise ValueError(f"{path}: missing non-empty string 'name'")
    panic_re = raw.get("panic_stderr_regex", DEFAULT_PANIC_REGEX)
    abort_re = raw.get("abort_stderr_regex", DEFAULT_ABORT_REGEX)
    if not isinstance(panic_re, str) or not isinstance(abort_re, str):
        raise ValueError(f"{path}: panic_stderr_regex and abort_stderr_regex must be strings")
    caps_raw = raw.get("capabilities", {})
    if not isinstance(caps_raw, dict):
        raise ValueError(f"{path}: [capabilities] must be a table")
    backends_raw = caps_raw.get("backends", ["aot"])
    if (
        not isinstance(backends_raw, list)
        or not backends_raw
        or not all(isinstance(item, str) and item in {"aot", "jit", "run"} for item in backends_raw)
    ):
        raise ValueError(f"{path}: capabilities.backends must be a non-empty list of aot|jit|run")
    caps = Capabilities(
        stages=_as_bool(caps_raw, "stages", False),
        backends=tuple(backends_raw),
        interfaces=_as_bool(caps_raw, "interfaces", False),
        inspect=_as_bool(caps_raw, "inspect", False),
        fmt=_as_bool(caps_raw, "fmt", False),
        lint=_as_bool(caps_raw, "lint", False),
        stack_promote=_as_bool(caps_raw, "stack_promote", False),
        horn_ir=_as_bool(caps_raw, "horn_ir", False),
        budget=_as_bool(caps_raw, "budget", False),
        gc_stress=_as_bool(caps_raw, "gc_stress", False),
    )
    return CutProfile(
        name=name,
        panic_stderr_regex=panic_re,
        abort_stderr_regex=abort_re,
        capabilities=caps,
    )
