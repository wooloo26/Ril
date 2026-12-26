//! Overlap filtering, package edit application, and transactional regression guardrails.

use std::collections::BTreeMap;

use lang_access::AnalysisMode;
use lang_session::VirtualPackage;
use lang_source::{
    diag::{Code, Severity},
    fix::{FixKind, FixSafety, TextEdit},
    span::FileId,
};

use super::{CandidateFix, SkippedFix, first_edit_path};
use crate::{Compiler, PartialAnalysis};

/// Returns a deterministic non-overlapping subset of `edits` (per file, sorted by start/end).
/// Zero-width insertions at the exact same byte offset are treated as overlapping so that
/// only the first insertion is kept.
pub fn filter_non_overlapping_edits(mut edits: Vec<TextEdit>) -> Vec<TextEdit> {
    edits.sort_by_key(|e| (e.span.file.0, e.span.start, e.span.end));
    let mut occupied: BTreeMap<FileId, Vec<(usize, usize)>> = BTreeMap::new();
    let mut selected = Vec::new();
    for edit in edits {
        let conflicts = occupied.get(&edit.span.file).is_some_and(|ranges| {
            ranges
                .iter()
                .any(|&(s, e)| spans_overlap(s, e, edit.span.start, edit.span.end))
        });
        if conflicts {
            continue;
        }
        occupied
            .entry(edit.span.file)
            .or_default()
            .push((edit.span.start, edit.span.end));
        selected.push(edit);
    }
    selected
}

pub(super) fn select_non_overlapping(candidates: Vec<CandidateFix>) -> Vec<CandidateFix> {
    let mut occupied: BTreeMap<FileId, Vec<(usize, usize)>> = BTreeMap::new();
    let mut chosen = Vec::new();
    for cand in candidates {
        let conflicts = cand.fix.edits.iter().any(|edit| {
            occupied.get(&edit.span.file).is_some_and(|ranges| {
                ranges
                    .iter()
                    .any(|&(s, e)| spans_overlap(s, e, edit.span.start, edit.span.end))
            })
        });
        if conflicts {
            continue;
        }
        for edit in &cand.fix.edits {
            occupied
                .entry(edit.span.file)
                .or_default()
                .push((edit.span.start, edit.span.end));
        }
        chosen.push(cand);
    }
    chosen
}

pub(super) const fn spans_overlap(
    a_start: usize,
    a_end: usize,
    b_start: usize,
    b_end: usize,
) -> bool {
    if a_start == a_end && b_start == b_end {
        return a_start == b_start;
    }
    a_start < b_end && b_start < a_end
}

pub(super) fn error_codes_of(partial: &PartialAnalysis) -> BTreeMap<String, usize> {
    let mut counts = BTreeMap::new();
    for d in &partial.diagnostics {
        if d.severity == Severity::Error {
            let code = d.code.map_or("ERR", Code::as_str).to_owned();
            *counts.entry(code).or_insert(0) += 1;
        }
    }
    counts
}

fn containment_regression(
    before: &BTreeMap<String, usize>,
    after: &BTreeMap<String, usize>,
) -> Option<&'static str> {
    for code in [
        Code::E0608,
        Code::E0616,
        Code::E0625,
        Code::E0523,
        Code::E0524,
        Code::E0409,
        Code::E0910,
    ] {
        let key = code.as_str();
        let prev = before.get(key).copied().unwrap_or(0);
        let next = after.get(key).copied().unwrap_or(0);
        if next > prev {
            return Some(key);
        }
    }
    None
}

fn apply_edits_to_package(
    pkg: &VirtualPackage,
    partial: &PartialAnalysis,
    fixes: &[&CandidateFix],
) -> Option<VirtualPackage> {
    let mut by_file: BTreeMap<FileId, Vec<&TextEdit>> = BTreeMap::new();
    for cand in fixes {
        for edit in &cand.fix.edits {
            by_file.entry(edit.span.file).or_default().push(edit);
        }
    }
    let mut next_pkg = pkg.clone();
    for (file_id, mut edits) in by_file {
        let sf = partial.sources.get(file_id)?;
        let mut text = sf.text().to_owned();
        edits.sort_by_key(|b| std::cmp::Reverse((b.span.start, b.span.end)));
        for edit in edits {
            if edit.span.start > edit.span.end
                || edit.span.end > text.len()
                || !text.is_char_boundary(edit.span.start)
                || !text.is_char_boundary(edit.span.end)
            {
                return None;
            }
            text.replace_range(edit.span.start..edit.span.end, &edit.replacement);
        }
        next_pkg.insert(sf.path().to_path_buf(), text.into_bytes());
    }
    Some(next_pkg)
}

fn batch_is_safe(
    compiler: &Compiler,
    candidate_pkg: &VirtualPackage,
    baseline_errors: &BTreeMap<String, usize>,
    check_total_errors: bool,
) -> Result<(), String> {
    let check = compiler.analyze_partial_with_mode(candidate_pkg, AnalysisMode::Check);
    if check.stage == "parse" {
        return Err("edit introduced syntax error".into());
    }
    let after_errors = error_codes_of(&check);
    if let Some(code) = containment_regression(baseline_errors, &after_errors) {
        return Err(format!("edit introduced containment error {code}"));
    }
    if check_total_errors {
        let prev_total: usize = baseline_errors.values().sum();
        let next_total: usize = after_errors.values().sum();
        if next_total > prev_total {
            return Err("edit increased compiler error count".into());
        }
    }
    Ok(())
}

pub(super) fn apply_with_guardrails(
    compiler: &Compiler,
    pkg: &mut VirtualPackage,
    partial: &PartialAnalysis,
    selected: Vec<CandidateFix>,
    baseline_errors: &BTreeMap<String, usize>,
    skipped: &mut Vec<SkippedFix>,
) -> (Vec<CandidateFix>, usize) {
    let refs: Vec<&CandidateFix> = selected.iter().collect();
    let needs_error_check =
        |c: &CandidateFix| c.fix.safety == FixSafety::Unsafe || c.fix.kind == FixKind::Lint;
    let batch_check_errors = selected.iter().any(needs_error_check);
    if let Some(candidate_pkg) = apply_edits_to_package(pkg, partial, &refs)
        && batch_is_safe(
            compiler,
            &candidate_pkg,
            baseline_errors,
            batch_check_errors,
        )
        .is_ok()
    {
        *pkg = candidate_pkg;
        return (selected, 0);
    }

    // Batch regressed — isolate individually and keep only non-regressing fixes.
    let mut accepted = Vec::new();
    let mut dropped = 0;
    for cand in selected {
        let single_check_errors = needs_error_check(&cand);
        let Some(candidate_pkg) = apply_edits_to_package(pkg, partial, &[&cand]) else {
            dropped += 1;
            continue;
        };
        match batch_is_safe(
            compiler,
            &candidate_pkg,
            baseline_errors,
            single_check_errors,
        ) {
            Ok(()) => {
                // Only commit single fix if it does not conflict with already-accepted edits;
                // because `selected` is already non-overlapping, re-applying accepted + cand together works.
                accepted.push(cand);
                let acc_refs: Vec<&CandidateFix> = accepted.iter().collect();
                if let Some(combined) = apply_edits_to_package(pkg, partial, &acc_refs)
                    && batch_is_safe(
                        compiler,
                        &combined,
                        baseline_errors,
                        accepted.iter().any(needs_error_check),
                    )
                    .is_ok()
                {
                    continue;
                }
                if let Some(bad) = accepted.pop() {
                    dropped += 1;
                    skipped.push(SkippedFix {
                        file: first_edit_path(&bad.fix, partial),
                        code: bad.code,
                        title: bad.fix.title,
                        safety: bad.fix.safety,
                        reason: "rolled back: conflicted with another fix in pass".into(),
                        capability_delta: bad.fix.delta,
                    });
                }
            }
            Err(reason) => {
                dropped += 1;
                skipped.push(SkippedFix {
                    file: first_edit_path(&cand.fix, partial),
                    code: cand.code,
                    title: cand.fix.title,
                    safety: cand.fix.safety,
                    reason: format!("rolled back: {reason}"),
                    capability_delta: cand.fix.delta,
                });
            }
        }
    }
    if !accepted.is_empty() {
        let acc_refs: Vec<&CandidateFix> = accepted.iter().collect();
        if let Some(combined) = apply_edits_to_package(pkg, partial, &acc_refs) {
            *pkg = combined;
        }
    }
    (accepted, dropped)
}
