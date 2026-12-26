"""Copy-on-write derive draft lifecycle helpers."""

from __future__ import annotations

from typing import TYPE_CHECKING, Any

from .values import _UNIT, _clone, _RilDraft

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _draft_begin(rt: _RilRuntime, base: Any) -> _RilDraft:
    return _RilDraft(base, _clone(rt, base))


def _draft_read(rt: _RilRuntime, d: Any) -> Any:
    return d.copy if isinstance(d, _RilDraft) else d


def _draft_commit(rt: _RilRuntime, d: Any) -> Any:
    if isinstance(d, _RilDraft):
        d.active = False
        return d.copy
    return d


def _draft_abort(rt: _RilRuntime, d: Any) -> Any:
    if isinstance(d, _RilDraft):
        d.active = False
    return _UNIT
