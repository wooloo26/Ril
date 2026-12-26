from __future__ import annotations

import ast
import builtins
from pathlib import Path

from ril_rt import _Ops

PKG_DIR = Path(__file__).resolve().parent.parent / "ril_rt"

BUNDLED_MODULES = [
    "values.py",
    "vm.py",
    "math_fmt.py",
    "str_bytes.py",
    "collections.py",
    "derive.py",
    "arena.py",
    "sys_buf.py",
    "atomics.py",
    "par_sync.py",
    "host_stdio.py",
    "host_time.py",
    "conc.py",
    "host_os.py",
    "host_net.py",
    "ffi.py",
]


def test_no_duplicate_top_level_definitions_or_builtin_shadowing() -> None:
    builtin_names = set(dir(builtins))
    defined_by: dict[str, str] = {}

    for mod_name in BUNDLED_MODULES:
        path = PKG_DIR / mod_name
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in tree.body:
            names: list[str] = []
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                names.append(node.name)
            elif isinstance(node, ast.Assign):
                for tgt in node.targets:
                    if isinstance(tgt, ast.Name):
                        names.append(tgt.id)
            elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
                names.append(node.target.id)
            elif isinstance(node, ast.TypeAlias):
                names.append(node.name.id)

            for name in names:
                assert name not in builtin_names, (
                    f"{mod_name} defines top-level `{name}` which shadows Python builtin"
                )
                assert name not in defined_by, (
                    f"duplicate top-level `{name}` in {mod_name} and {defined_by[name]} "
                    "(would collide in flat single-file bundle)"
                )
                defined_by[name] = mod_name


def test_every_op_function_is_registered_on_ops_namespace() -> None:
    op_count = 0
    for mod_name in BUNDLED_MODULES:
        path = PKG_DIR / mod_name
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and node.name.startswith("_op_"):
                op_name = node.name.removeprefix("_op_")
                assert hasattr(_Ops, op_name), (
                    f"{mod_name} defines `{node.name}` but did not register `_Ops.{op_name}`"
                )
                op_count += 1
    assert op_count >= 150


def test_no_indented_relative_imports_in_bundled_modules() -> None:
    for mod_name in BUNDLED_MODULES:
        path = PKG_DIR / mod_name
        in_type_checking = False
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            stripped = line.strip()
            if not line.startswith((" ", "\t")):
                in_type_checking = stripped == "if TYPE_CHECKING:"
                continue
            if not in_type_checking and stripped.startswith("from ."):
                raise AssertionError(
                    f"{mod_name}:{lineno} has indented relative import outside TYPE_CHECKING: `{stripped}`"
                )
