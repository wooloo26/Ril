"""Parsers for declarative Ril suites (`tests/*.ril`), SPEC fences, and doc tests."""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

from conformance_check.profile import TIERS

CODE_RE = re.compile(r"^E\d{4}$")
NAME_RE = re.compile(r"^[A-Za-z0-9_-]+$")
VALID_STAGES = frozenset({"source", "lex", "parse", "hir", "type", "access", "mir", "run"})
VALID_UNITS = frozenset({"bin", "lib", "snippet"})
IGNORED_DIRS = frozenset({".git", "target", ".ril-cache", "node_modules", ".lake", ".venv"})

SUITE_TIER_MAP: dict[str, str] = {
    "source": "T0",
    "self_check": "T0",
    "lexer": "T0",
    "syntax": "T0",
    "types": "T1",
    "patterns": "T1",
    "runtime_core": "T1",
    "access": "T2",
    "obligations": "T2",
    "via_compat": "T2",
    "concurrency_isolation": "T2",
    "concurrency_deterministic": "T2",
    "runtime_effects": "T4",
    "meta": "T5",
    "modules": "T6",
}


@dataclass
class VirtualFile:
    data: bytearray = field(default_factory=bytearray)
    suite_lines: list[int] = field(default_factory=list)

    def push_line(self, line: str, suite_line: int) -> None:
        self.data.extend(line.encode("utf-8"))
        self.suite_lines.append(suite_line)

    def clone(self) -> VirtualFile:
        return VirtualFile(data=bytearray(self.data), suite_lines=list(self.suite_lines))

    def append(self, other: VirtualFile) -> None:
        self.data.extend(other.data)
        self.suite_lines.extend(other.suite_lines)


@dataclass
class VirtualPackage:
    unit: str
    entry: str
    files: dict[str, VirtualFile] = field(default_factory=dict)
    budget: int | None = None

    @classmethod
    def create(cls, unit: str, budget: int | None = None) -> VirtualPackage:
        return cls(unit=unit, entry="pkg/main.ril", files={}, budget=budget)


@dataclass
class SuiteCase:
    suite: str
    case_id: str
    line: int
    tier: str
    mode: str
    expected_code: str | None
    panic_message: str | None
    stage: str
    pkg: VirtualPackage
    baseline: VirtualPackage | None = None
    primary: str | None = None
    forbidden: list[str] = field(default_factory=list)
    markers: list[tuple[int, str]] = field(default_factory=list)
    signatures: list[tuple[str, str]] = field(default_factory=list)
    backend: str = "both"
    expect_stdout: bytes | None = None
    expect_exit: int | None = None
    source_path: Path | None = None

    @property
    def full_id(self) -> str:
        return f"{self.suite}::{self.case_id}"


@dataclass(frozen=True)
class ParsedSuite:
    name: str
    path: Path
    cases: tuple[SuiteCase, ...]


class Shield:
    """Tracks raw/quoted/interpolated string state so inner directives are ignored."""

    def __init__(self) -> None:
        self._stack: list[tuple[str, int]] = []

    def exposed(self) -> bool:
        return not self._stack

    def scan(self, line: str) -> None:
        raw = line.encode("utf-8")
        idx = 0
        length = len(raw)
        while idx < length:
            top = self._stack[-1] if self._stack else None
            if top is not None and top[0] == "raw":
                hashes = top[1]
                if (
                    raw[idx] == ord('"')
                    and idx + 1 + hashes <= length
                    and all(raw[idx + 1 + j] == ord("#") for j in range(hashes))
                ):
                    idx += 1 + hashes
                    self._stack.pop()
                else:
                    idx += 1
                continue
            if top is not None and top[0] in {"str_interp", "str_plain"}:
                interp = top[0] == "str_interp"
                ch = raw[idx]
                if ch == ord("\\"):
                    idx += 2
                elif ch in (ord('"'), ord("\n")):
                    idx += 1
                    self._stack.pop()
                elif interp and ch == ord("{"):
                    if idx + 1 < length and raw[idx + 1] == ord("{"):
                        idx += 2
                    else:
                        idx += 1
                        self._stack.append(("interp", 1))
                elif interp and ch == ord("}"):
                    if idx + 1 < length and raw[idx + 1] == ord("}"):
                        idx += 2
                    else:
                        idx += 1
                else:
                    idx += 1
                continue
            if raw[idx : idx + 2] == b"--":
                break
            if raw[idx : idx + 6] == b'bytes"':
                self._stack.append(("str_plain", 0))
                idx += 6
                continue
            ch = raw[idx]
            if ch == ord("#"):
                j = idx + 1
                while j < length and raw[j] == ord("#"):
                    j += 1
                hashes = j - idx
                if j < length and raw[j] == ord('"'):
                    self._stack.append(("raw", hashes))
                    idx = j + 1
                else:
                    idx = j
                continue
            if ch == ord('"'):
                self._stack.append(("str_interp", 0))
                idx += 1
                continue
            if top is not None and top[0] == "interp":
                depth = top[1]
                if ch == ord("{"):
                    self._stack[-1] = ("interp", depth + 1)
                elif ch == ord("}"):
                    if depth == 1:
                        self._stack.pop()
                    else:
                        self._stack[-1] = ("interp", depth - 1)
            idx += 1


def _split_word(text: str) -> tuple[str, str]:
    parts = text.split(None, 1)
    if len(parts) == 1:
        return parts[0], ""
    return parts[0], parts[1].strip()


def _unquote(text: str) -> str:
    if len(text) >= 2 and text.startswith('"') and text.endswith('"'):
        return text[1:-1]
    return text


def _validate_code(text: str, path: Path, line: int) -> str:
    if not CODE_RE.match(text):
        raise ValueError(f"{path}:{line}: invalid diagnostic code {text!r}")
    return text


def _validate_virtual_path(text: str, path: Path, line: int) -> str:
    parts = text.split("/")
    if (
        not text.endswith(".ril")
        or any(ch.isspace() for ch in text)
        or any(p in ("", ".", "..") or "\\" in p or ":" in p for p in parts)
    ):
        raise ValueError(f"{path}:{line}: invalid virtual path {text!r}")
    return text


class _FileSet:
    def __init__(self, unit: str, budget: int | None) -> None:
        self.pkg = VirtualPackage.create(unit, budget)
        self.active = self.pkg.entry
        self.explicit = False
        self.started = False

    def select_file(self, vpath: str, path: Path, line: int) -> None:
        if vpath in self.pkg.files:
            raise ValueError(f"{path}:{line}: duplicate virtual file {vpath}")
        self.pkg.files[vpath] = VirtualFile()
        self.active = vpath
        self.explicit = True
        self.started = False

    def add_source(self, text: str, line: int) -> None:
        if not self.started and not self.explicit and not text.strip():
            return
        vf = self.pkg.files.setdefault(self.active, VirtualFile())
        vf.push_line(text, line)
        self.started = True

    def add_bytes(self, hex_str: str, path: Path, line: int) -> None:
        if self.started:
            raise ValueError(f"{path}:{line}: @bytes-hex must supply the entire active file")
        tokens = hex_str.split()
        if not tokens:
            raise ValueError(f"{path}:{line}: @bytes-hex requires at least one byte")
        out = bytearray()
        for tok in tokens:
            if len(tok) != 2:
                raise ValueError(f"{path}:{line}: invalid hex byte {tok!r}")
            out.append(int(tok, 16))
        vf = self.pkg.files.setdefault(self.active, VirtualFile())
        vf.data = out
        vf.suite_lines = [line] * (out.count(b"\n") + 1)
        self.started = True

    def finish(self, prelude: VirtualFile | None, path: Path, line: int) -> VirtualPackage:
        if self.pkg.entry not in self.pkg.files:
            if len(self.pkg.files) == 1:
                self.pkg.entry = next(iter(self.pkg.files))
            elif self.pkg.files:
                raise ValueError(f"{path}:{line}: multi-file case needs {self.pkg.entry}")
        entry_file = self.pkg.files.setdefault(self.pkg.entry, VirtualFile())
        if prelude is not None:
            combined = prelude.clone()
            combined.append(entry_file)
            self.pkg.files[self.pkg.entry] = combined
        return self.pkg


class _CaseBuilder:
    def __init__(
        self,
        suite_name: str,
        arg: str,
        line: int,
        default_stage: str,
        path: Path,
    ) -> None:
        fields = arg.split()
        if len(fields) < 2:
            raise ValueError(f"{path}:{line}: @case requires id and mode")
        case_id = fields[0]
        if not NAME_RE.match(case_id):
            raise ValueError(f"{path}:{line}: invalid case id {case_id!r}")
        mode_tok = fields[1]
        idx = 2
        expected_code: str | None = None
        panic_message: str | None = None
        if mode_tok in ("compile-fail", "compat-fail"):
            if idx >= len(fields):
                raise ValueError(f"{path}:{line}: {mode_tok} requires expected code")
            expected_code = _validate_code(fields[idx], path, line)
            idx += 1
        elif mode_tok == "run-panic":
            msg_tokens: list[str] = []
            while (
                idx < len(fields)
                and "=" not in fields[idx]
                and fields[idx] not in ("no-prelude", "raw-slice")
            ):
                msg_tokens.append(fields[idx])
                idx += 1
            if msg_tokens:
                panic_message = _unquote(" ".join(msg_tokens))
        elif mode_tok not in ("compile-pass", "compat-pass", "run-pass", "run-abort"):
            raise ValueError(f"{path}:{line}: unknown case mode {mode_tok!r}")

        is_run = mode_tok in ("run-pass", "run-panic", "run-abort")
        stage = "run" if is_run else default_stage
        unit = "bin" if stage == "run" else "snippet"
        tier_override: str | None = None
        no_prelude = False
        raw_slice = False
        budget: int | None = None
        backend = "both"
        seen_opts: set[str] = set()
        for opt in fields[idx:]:
            key, sep, val = opt.partition("=")
            if key in seen_opts:
                raise ValueError(f"{path}:{line}: duplicate option {key!r}")
            seen_opts.add(key)
            if key == "no-prelude" and not sep:
                no_prelude = True
            elif key == "raw-slice" and not sep:
                raw_slice = True
            elif key == "stage" and sep and val in VALID_STAGES:
                stage = val
            elif key == "unit" and sep and val in VALID_UNITS:
                unit = val
            elif key == "tier" and sep and val in TIERS:
                tier_override = val
            elif key == "budget" and sep:
                budget = int(val)
            elif key == "backend" and sep and val in ("both", "jit", "aot"):
                backend = val
            else:
                raise ValueError(f"{path}:{line}: unknown option {opt!r}")

        tier = tier_override or SUITE_TIER_MAP.get(suite_name, "T2")
        self.path = path
        self.case = SuiteCase(
            suite=suite_name,
            case_id=case_id,
            line=line,
            tier=tier,
            mode=mode_tok,
            expected_code=expected_code,
            panic_message=panic_message,
            stage=stage,
            pkg=VirtualPackage.create(unit, budget),
            backend=backend,
            source_path=path,
        )
        self.current = _FileSet(unit, budget)
        self.no_prelude = no_prelude
        self.raw_slice = raw_slice
        self.whole_bytes = False
        self.previous_line: int | None = None
        self.compat = "await" if mode_tok in ("compat-pass", "compat-fail") else "none"

    def directive(self, key: str, value: str, line: int, prelude: VirtualFile | None) -> None:
        if key == "file":
            self._require_source(line)
            self.current.select_file(
                _validate_virtual_path(value, self.path, line), self.path, line
            )
            self.previous_line = None
            self.whole_bytes = False
        elif key == "forbid":
            tokens = [t for t in re.split(r"[\s,]+", value) if t]
            if not tokens:
                raise ValueError(f"{self.path}:{line}: @forbid requires at least one code")
            for tok in tokens:
                self.case.forbidden.append(_validate_code(tok, self.path, line))
        elif key == "bytes-hex":
            self._require_source(line)
            self.current.add_bytes(value, self.path, line)
            self.previous_line = line
            self.whole_bytes = True
        elif key == "expect-primary":
            if self.case.primary is not None:
                raise ValueError(f"{self.path}:{line}: duplicate @expect-primary")
            self.case.primary = _validate_code(value, self.path, line)
        elif key == "expect-sig":
            name, sig = _split_word(value)
            if not name or not (len(sig) >= 2 and sig.startswith('"') and sig.endswith('"')):
                raise ValueError(f"{self.path}:{line}: invalid @expect-sig")
            self.case.signatures.append((name, sig[1:-1]))
        elif key == "expect-stdout":
            chunk = (_unquote(value) + "\n").encode("utf-8")
            if self.case.expect_stdout is None:
                self.case.expect_stdout = chunk
            else:
                self.case.expect_stdout += chunk
        elif key == "expect-exit":
            if self.case.expect_exit is not None:
                raise ValueError(f"{self.path}:{line}: duplicate @expect-exit")
            self.case.expect_exit = int(value)
        elif key == "baseline" and not value and self.compat == "await":
            self.compat = "baseline"
        elif key == "revision" and not value and self.compat == "baseline":
            budget = self.current.pkg.budget
            effective_prelude = None if self.no_prelude else prelude
            self.case.baseline = self.current.finish(effective_prelude, self.path, self.case.line)
            self.current = _FileSet(self.case.pkg.unit, budget)
            self.compat = "revision"
            self.previous_line = None
            self.whole_bytes = False
        else:
            raise ValueError(f"{self.path}:{line}: unknown or misplaced directive @{key}")

    def source(self, text: str, line: int) -> None:
        if text.strip():
            self._require_source(line)
            if self.whole_bytes:
                raise ValueError(f"{self.path}:{line}: @bytes-hex cannot mix with text source")
            self.previous_line = line
        if not self.whole_bytes:
            self.current.add_source(text, line)

    def _require_source(self, line: int) -> None:
        if self.compat == "await":
            raise ValueError(f"{self.path}:{line}: expected @baseline before source")

    def finish(self, prelude: VirtualFile | None) -> SuiteCase:
        if self.case.mode in ("compat-pass", "compat-fail") and self.compat != "revision":
            raise ValueError(f"{self.path}:{self.case.line}: compat case missing revision")
        effective_prelude = None if self.no_prelude else prelude
        self.case.pkg = self.current.finish(effective_prelude, self.path, self.case.line)
        return self.case


def parse_suite(path: Path, source: str | None = None) -> ParsedSuite:
    text = path.read_text(encoding="utf-8") if source is None else source
    suite_name: str | None = None
    default_stage: str | None = None
    prelude: VirtualFile | None = None
    current: _CaseBuilder | None = None
    cases: list[SuiteCase] = []
    seen_ids: set[str] = set()
    shield = Shield()

    for line_no, raw_line in enumerate(text.splitlines(keepends=True), start=1):
        visible = shield.exposed()
        heading = raw_line.rstrip("\r\n")
        stripped = raw_line.strip()
        if visible and heading.startswith("-- @"):
            key, arg = _split_word(heading[4:])
            if key == "suite" and not cases and current is None and prelude is None:
                if not NAME_RE.match(arg) or suite_name is not None:
                    raise ValueError(f"{path}:{line_no}: invalid or duplicate @suite")
                suite_name = arg
            elif key == "default_stage" and current is None:
                if arg not in VALID_STAGES or default_stage is not None:
                    raise ValueError(f"{path}:{line_no}: invalid or duplicate @default_stage")
                default_stage = arg
            elif key == "prelude" and current is None and not arg:
                if prelude is not None:
                    raise ValueError(f"{path}:{line_no}: duplicate @prelude")
                prelude = VirtualFile()
            elif key == "case":
                if suite_name is None:
                    raise ValueError(f"{path}:{line_no}: @case before @suite")
                if current is not None:
                    cases.append(current.finish(prelude))
                builder = _CaseBuilder(
                    suite_name=suite_name,
                    arg=arg,
                    line=line_no,
                    default_stage=default_stage or "access",
                    path=path,
                )
                if builder.case.case_id in seen_ids:
                    raise ValueError(
                        f"{path}:{line_no}: duplicate case id {builder.case.case_id!r}"
                    )
                seen_ids.add(builder.case.case_id)
                current = builder
            else:
                if current is None:
                    raise ValueError(f"{path}:{line_no}: unexpected @{key} outside a case")
                current.directive(key, arg, line_no, prelude)
        elif current is not None:
            if visible and stripped.startswith("-- ^ "):
                code = _validate_code(stripped[5:].strip(), path, line_no)
                if current.previous_line is None:
                    raise ValueError(f"{path}:{line_no}: diagnostic marker has no preceding source")
                current.case.markers.append((current.previous_line, code))
            else:
                if not current.raw_slice:
                    shield.scan(raw_line)
                current.source(raw_line, line_no)
        elif prelude is not None:
            shield.scan(raw_line)
            prelude.push_line(raw_line, line_no)
        elif not stripped or stripped.startswith("--"):
            continue
        else:
            raise ValueError(f"{path}:{line_no}: source outside @prelude or @case")

    if current is not None:
        cases.append(current.finish(prelude))
    if suite_name is None:
        raise ValueError(f"{path}:1: missing @suite")
    if not cases:
        raise ValueError(f"{path}:1: suite has no cases")
    return ParsedSuite(name=suite_name, path=path, cases=tuple(cases))


def _spec_virtual_path(filename: str) -> str:
    if filename.startswith(("ril/", "pkg/")):
        return filename
    return f"pkg/{filename}"


def parse_spec_suite(path: Path, stage: str = "access", source: str | None = None) -> ParsedSuite:
    text = path.read_text(encoding="utf-8") if source is None else source
    open_fence: tuple[int, int, bool] | None = None
    cases: list[SuiteCase] = []
    contexts: list[list[tuple[int, str]]] = []
    modules: dict[str, VirtualFile] = {}
    snippet: list[tuple[int, str]] = []

    for line_no, raw_line in enumerate(text.splitlines(keepends=True), start=1):
        trimmed = raw_line.strip()
        ticks = len(trimmed) - len(trimmed.lstrip("`"))
        if open_fence is not None:
            count, start, is_ril = open_fence
            if ticks >= count and not trimmed[ticks:]:
                if is_ril:
                    filename: str | None = None
                    for _, sline in snippet:
                        s_strip = sline.strip()
                        if s_strip.startswith("-- File: "):
                            filename = s_strip[len("-- File: ") :].strip()
                            break
                    pkg = VirtualPackage.create("snippet")
                    if filename is not None:
                        pkg.entry = _spec_virtual_path(filename)
                    vf = pkg.files.setdefault(pkg.entry, VirtualFile())
                    for num, sline in snippet:
                        vf.push_line(sline, num)
                    if filename is not None:
                        modules[pkg.entry] = vf.clone()
                    ctx: list[tuple[int, str]] = []
                    for num, sline in snippet:
                        if sline.startswith("-- Context: "):
                            ctx.append(
                                (num, _spec_virtual_path(sline[len("-- Context: ") :].strip()))
                            )
                    contexts.append(ctx)
                    cases.append(
                        SuiteCase(
                            suite="spec",
                            case_id=f"line_{start}",
                            line=start,
                            tier="T7",
                            mode="compile-pass",
                            expected_code=None,
                            panic_message=None,
                            stage=stage,
                            pkg=pkg,
                            source_path=path,
                        )
                    )
                    snippet.clear()
                open_fence = None
            elif is_ril:
                snippet.append((line_no, raw_line))
        elif ticks >= 3:
            lang = trimmed[ticks:].strip()
            open_fence = (ticks, line_no, lang == "ril")

    if open_fence is not None:
        raise ValueError(f"{path}:{open_fence[1]}: unclosed Markdown fence")
    if not cases:
        raise ValueError(f"{path}: no Ril snippets")

    for case, ctx in zip(cases, contexts, strict=True):
        for line_no, dep in ctx:
            dep_file = modules.get(dep)
            if dep_file is None:
                raise ValueError(f"{path}:{line_no}: missing named snippet {dep}")
            case.pkg.files.setdefault(dep, dep_file.clone())

    return ParsedSuite(name="spec", path=path, cases=tuple(cases))


def parse_doc_suite(
    path: Path, stage: str = "access", source: str | None = None
) -> ParsedSuite | None:
    text = path.read_text(encoding="utf-8") if source is None else source
    open_fence: tuple[int, int, str] | None = None
    snippet: list[tuple[int, str]] = []
    cases: list[SuiteCase] = []

    for line_no, raw_line in enumerate(text.splitlines(keepends=True), start=1):
        ltrimmed = raw_line.lstrip()
        if ltrimmed.startswith("--"):
            after = ltrimmed[2:]
            content = after[1:] if after.startswith(" ") else after
            fence_text = content.strip()
            ticks = len(fence_text) - len(fence_text.lstrip("`"))
            if open_fence is not None:
                count, start, kind = open_fence
                if ticks >= count and not fence_text[ticks:]:
                    if kind == "check":
                        pkg = VirtualPackage.create("snippet")
                        vf = pkg.files.setdefault(pkg.entry, VirtualFile())
                        for num, sline in snippet:
                            vf.push_line(sline, num)
                        cases.append(
                            SuiteCase(
                                suite=f"doc/{path.stem}",
                                case_id=f"line_{start}",
                                line=start,
                                tier="T7",
                                mode="compile-pass",
                                expected_code=None,
                                panic_message=None,
                                stage=stage,
                                pkg=pkg,
                                source_path=path,
                            )
                        )
                    snippet.clear()
                    open_fence = None
                elif kind == "check":
                    code = content if content.endswith("\n") else content + "\n"
                    snippet.append((line_no, code))
            elif ticks >= 3:
                info = fence_text[ticks:].strip()
                parts = [p.strip() for p in info.split(",") if p.strip()]
                if parts and parts[0] == "ril":
                    ignored = False
                    for flag in parts[1:]:
                        if flag == "ignore":
                            ignored = True
                        elif flag == "no_run":
                            pass
                        else:
                            raise ValueError(
                                f"{path}:{line_no}: unknown doc fence modifier {flag!r}"
                            )
                    kind = "ignore" if ignored else "check"
                else:
                    kind = "other"
                open_fence = (ticks, line_no, kind)
        elif open_fence is not None:
            raise ValueError(f"{path}:{open_fence[1]}: unclosed doc-comment code fence")

    if open_fence is not None:
        raise ValueError(f"{path}:{open_fence[1]}: unclosed doc-comment code fence")
    if not cases:
        return None
    return ParsedSuite(name=f"doc/{path.stem}", path=path, cases=tuple(cases))


def discover_doc_suites(root: Path, stage: str = "access") -> list[ParsedSuite]:
    files: list[Path] = []
    if root.is_file():
        files.append(root)
    else:
        for path in sorted(root.rglob("*.ril")):
            if any(part in IGNORED_DIRS for part in path.relative_to(root).parts):
                continue
            if path.name.endswith(".d.ril"):
                continue
            files.append(path)
    suites: list[ParsedSuite] = []
    for file in files:
        parsed = parse_doc_suite(file, stage=stage)
        if parsed is not None:
            suites.append(parsed)
    return suites


def parse_compile_fail_md(path: Path, source: str | None = None) -> ParsedSuite:
    """Parses fenced ```` ```ril ```` compile-fail blocks from a Markdown conformance suite."""
    text = path.read_text(encoding="utf-8") if source is None else source
    suite_name = f"compile_fail/{path.stem}"
    open_fence: tuple[int, int, bool] | None = None
    snippet: list[tuple[int, str]] = []
    cases: list[SuiteCase] = []
    seen_ids: set[str] = set()

    for line_no, raw_line in enumerate(text.splitlines(keepends=True), start=1):
        trimmed = raw_line.strip()
        ticks = len(trimmed) - len(trimmed.lstrip("`"))
        if open_fence is not None:
            count, start, is_ril = open_fence
            if ticks >= count and not trimmed[ticks:]:
                if is_ril:
                    case = _parse_md_fence_case(suite_name, path, start, snippet)
                    if case.case_id in seen_ids:
                        raise ValueError(f"{path}:{case.line}: duplicate case id {case.case_id!r}")
                    seen_ids.add(case.case_id)
                    cases.append(case)
                    snippet.clear()
                open_fence = None
            elif is_ril:
                snippet.append((line_no, raw_line))
        elif ticks >= 3:
            lang = trimmed[ticks:].strip()
            open_fence = (ticks, line_no, lang == "ril")

    if open_fence is not None:
        raise ValueError(f"{path}:{open_fence[1]}: unclosed Markdown fence")
    if not cases:
        raise ValueError(f"{path}: no compile-fail ril fences found")
    return ParsedSuite(name=suite_name, path=path, cases=tuple(cases))


def _parse_md_fence_case(
    suite_name: str,
    path: Path,
    fence_line: int,
    snippet: list[tuple[int, str]],
) -> SuiteCase:
    if not snippet:
        raise ValueError(f"{path}:{fence_line}: empty ril fence in compile-fail suite")
    first_line_no, first_raw = snippet[0]
    first_heading = first_raw.rstrip("\r\n")
    if not first_heading.startswith("-- @case "):
        raise ValueError(
            f"{path}:{first_line_no}: compile-fail fence must begin with column-0 '-- @case ...'"
        )
    arg = first_heading[len("-- @case ") :].strip()
    if not any(tok.startswith("tier=") for tok in arg.split()):
        raise ValueError(
            f"{path}:{first_line_no}: compile-fail fence requires explicit 'tier=T0..T7'"
        )
    if not any(tok.startswith("unit=") for tok in arg.split()):
        arg = f"{arg} unit=lib"
    builder = _CaseBuilder(
        suite_name=suite_name,
        arg=arg,
        line=first_line_no,
        default_stage="access",
        path=path,
    )
    if builder.case.mode != "compile-fail":
        raise ValueError(
            f"{path}:{first_line_no}: compile-fail Markdown fence must use 'compile-fail' mode"
        )
    shield = Shield()
    for line_no, raw_line in snippet[1:]:
        visible = shield.exposed()
        heading = raw_line.rstrip("\r\n")
        stripped = raw_line.strip()
        if visible and heading.startswith("-- @"):
            key, val = _split_word(heading[4:])
            builder.directive(key, val, line_no, None)
        elif visible and stripped.startswith("-- ^ "):
            code = _validate_code(stripped[5:].strip(), path, line_no)
            if builder.previous_line is None:
                raise ValueError(f"{path}:{line_no}: diagnostic marker has no preceding source")
            builder.case.markers.append((builder.previous_line, code))
        else:
            if not builder.raw_slice:
                shield.scan(raw_line)
            builder.source(raw_line, line_no)
    return builder.finish(None)


def discover_compile_fail_suites(root: Path) -> list[ParsedSuite]:
    if not root.is_dir():
        return []
    suites: list[ParsedSuite] = []
    seen_ids: set[str] = set()
    for md_path in sorted(root.glob("*.md")):
        parsed = parse_compile_fail_md(md_path)
        for case in parsed.cases:
            if case.case_id in seen_ids:
                raise ValueError(
                    f"{md_path}:{case.line}: duplicate compile-fail case id {case.case_id!r}"
                )
            seen_ids.add(case.case_id)
        suites.append(parsed)
    return suites
