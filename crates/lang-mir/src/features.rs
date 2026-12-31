//! MIR runtime feature analysis and embedded runtime section slicing.
//!
//! Computes the minimal `RuntimeFeatures` bitmask required by a lowered MIR `Program`, and
//! provides the shared `@ril-section` / `@ril-end-section` marker slicer used by the C11,
//! JavaScript, and Python backends.

use lang_abi::features::RuntimeFeatures;
use lang_abi::ops::RuntimeOp;
use lang_source::target::CompileTarget;

use crate::{FloatBinOp, FloatUnaryOp, Instruction, Program, Target, Terminator};

/// A task scope can handle all Ril effects locally while its JS or
/// Python host still needs to await the scheduler. Classify each export
/// separately after specialization, so ordinary code in the same module
/// keeps its synchronous calling convention.
pub(crate) fn mark_task_exports(program: &mut Program) {
    use crate::FunctionId;
    use std::collections::{HashMap, HashSet, VecDeque};

    if program.exports.is_empty() || !(program.target.is_js() || program.target.is_py()) {
        return;
    }
    let schedules = |op| {
        matches!(
            op,
            RuntimeOp::ConcSimEnter
                | RuntimeOp::ConcHostEnter
                | RuntimeOp::ConcScopeEnter
                | RuntimeOp::ConcSpawn
                | RuntimeOp::ConcJoin
                | RuntimeOp::ConcRace
                | RuntimeOp::ConcRaceAny
                | RuntimeOp::ConcSleepMs
                | RuntimeOp::ConcYield
                | RuntimeOp::ConcWaitFd
                | RuntimeOp::ConcNotifyWaitSince
                | RuntimeOp::ConcBlocking
        )
    };
    let mut callers: HashMap<FunctionId, Vec<FunctionId>> = HashMap::new();
    let mut pending = VecDeque::new();
    for (index, function) in program.functions.iter().enumerate() {
        let owner = FunctionId(index);
        let mut addresses = HashMap::new();
        let mut invokes_callbacks = false;
        let mut needs_scheduler = false;
        for block in crate::analysis::live_rpo(program, function)
            .into_iter()
            .filter_map(|bid| function.blocks.get(bid.0))
        {
            for (dst, inst) in &block.instructions {
                match inst {
                    Instruction::RuntimeCall { op, .. } => needs_scheduler |= schedules(*op),
                    Instruction::FunctionAddress(callee) => {
                        addresses.insert(*dst, *callee);
                    }
                    _ => {}
                }
            }
            if let Some(Terminator::Invoke {
                target, arguments, ..
            }) = &block.terminator
            {
                match target {
                    Target::Function(callee)
                    | Target::FunctionWithEnv {
                        function: callee, ..
                    } => callers.entry(*callee).or_default().push(owner),
                    Target::Runtime(RuntimeOp::ParJoin) => {
                        // Only the two fork operands execute. Other function
                        // values may just be data in an unrelated collection.
                        if let [left, _, _, right, ..] = arguments.as_slice() {
                            for address in [left, right] {
                                if let Some(&target) = addresses.get(address) {
                                    callers.entry(target).or_default().push(owner);
                                }
                            }
                        }
                    }
                    Target::Runtime(RuntimeOp::WithCtl | RuntimeOp::WithCtlFast)
                    | Target::Indirect { .. } => invokes_callbacks = true,
                    Target::Runtime(op) => needs_scheduler |= schedules(*op),
                    _ => {}
                }
            }
        }
        if needs_scheduler {
            pending.push_back(owner);
        } else if invokes_callbacks {
            for callee in addresses.into_values() {
                callers.entry(callee).or_default().push(owner);
            }
        }
    }
    let mut active = HashSet::new();
    while let Some(id) = pending.pop_front() {
        if active.insert(id)
            && let Some(users) = callers.remove(&id)
        {
            pending.extend(users);
        }
    }
    for export in &mut program.exports {
        export.is_async |= active.contains(&export.function);
    }
}

/// Computes the transitive `RuntimeFeatures` mask required by `program`.
///
/// When `reachable` is `Some(mask)`, only functions with `mask[fid] == true` are scanned.
pub fn required_runtime_features(program: &Program, reachable: Option<&[bool]>) -> RuntimeFeatures {
    let mut features = RuntimeFeatures::CORE;

    for (fid, func) in program.functions.iter().enumerate() {
        if let Some(mask) = reachable
            && !mask.get(fid).copied().unwrap_or(false)
        {
            continue;
        }
        for block in &func.blocks {
            for (_, inst) in &block.instructions {
                match inst {
                    Instruction::RuntimeCall { op, .. } => {
                        record_runtime_op(&mut features, program.target, *op);
                    }
                    Instruction::FloatUnaryOp { op, .. } | Instruction::F32UnaryOp { op, .. } => {
                        if !matches!(op, FloatUnaryOp::Neg) {
                            features |= RuntimeFeatures::MATH_FMT;
                        }
                        if matches!(inst, Instruction::F32UnaryOp { .. }) {
                            features |= RuntimeFeatures::MATH_FMT;
                        }
                    }
                    Instruction::Float(bits) | Instruction::FloatConst(bits)
                        if f64::from_bits(*bits).is_nan() =>
                    {
                        features |= RuntimeFeatures::MATH_FMT;
                    }
                    Instruction::FloatBinOp {
                        op: FloatBinOp::Div,
                        ..
                    } if program.target == CompileTarget::Py => {
                        features |= RuntimeFeatures::MATH_FMT;
                    }
                    Instruction::BitcastF64ToU64(_)
                    | Instruction::BitcastU64ToF64(_)
                    | Instruction::F32Const(_)
                    | Instruction::F64ToF32(_)
                    | Instruction::F32BinOp { .. }
                    | Instruction::IntToF32(_)
                    | Instruction::BitcastF32ToU32(_)
                    | Instruction::BitcastU32ToF32(_) => {
                        features |= RuntimeFeatures::MATH_FMT;
                    }
                    Instruction::StackArrayInit { .. } => {
                        features |= RuntimeFeatures::COLLECTIONS;
                    }
                    Instruction::StaticSlotAddr(idx) => {
                        if let Some(slot) = program.statics.get(*idx) {
                            match slot {
                                crate::StaticSlot::Atomic8(_)
                                | crate::StaticSlot::Atomic32(_)
                                | crate::StaticSlot::Atomic64(_) => {
                                    features |= RuntimeFeatures::ATOMICS;
                                }
                                crate::StaticSlot::CriticalCell { .. }
                                | crate::StaticSlot::IrqRingU8 { .. } => {
                                    features |= RuntimeFeatures::STATIC_IRQ;
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                match target {
                    Target::Runtime(op) => {
                        record_runtime_op(&mut features, program.target, *op);
                    }
                    Target::Draft(_) => {
                        features |= RuntimeFeatures::DERIVE;
                    }
                    Target::Foreign(_) => {
                        features |= RuntimeFeatures::FFI;
                    }
                    Target::Function(_)
                    | Target::FunctionWithEnv { .. }
                    | Target::Indirect { .. } => {}
                }
            }
        }
    }

    if !program.foreign_fns.is_empty() {
        features |= RuntimeFeatures::FFI;
        if program.foreign_fns.iter().any(|f| f.is_async) {
            features |= RuntimeFeatures::ASYNC;
        }
        if program.foreign_fns.iter().any(|f| {
            schema_uses_buffer(&f.result) || f.params.iter().any(|p| schema_uses_buffer(&p.schema))
        }) {
            features |= RuntimeFeatures::SYS_BUF;
        }
        if program.target == CompileTarget::C {
            // `lang-cgen-c::ffi` emits boundary helpers backed by `ril_arena_*` and packed arrays,
            // and validates float schemas with `<math.h>` (`isfinite` / `isnan`).
            features |= RuntimeFeatures::ARENA | RuntimeFeatures::COLLECTIONS;
            if program.foreign_fns.iter().any(|f| {
                schema_uses_float(&f.result)
                    || f.params.iter().any(|p| schema_uses_float(&p.schema))
            }) {
                features |= RuntimeFeatures::MATH_FMT;
            }
        }
    }

    if !program.exports.is_empty() {
        features |= RuntimeFeatures::FFI;
        if program.exports.iter().any(|e| e.is_async) {
            features |= RuntimeFeatures::ASYNC;
        }
        if program.exports.iter().any(|e| {
            schema_uses_buffer(&e.result) || e.params.iter().any(|p| schema_uses_buffer(&p.schema))
        }) {
            features |= RuntimeFeatures::SYS_BUF;
        }
        if program.target == CompileTarget::C {
            // `lang-cgen-c::header` marshals fixed-length arrays via `ril_packed_read_tagged`
            // and may validate float arguments via `<math.h>`.
            features |= RuntimeFeatures::COLLECTIONS;
            if program.exports.iter().any(|e| {
                schema_uses_float(&e.result)
                    || e.params.iter().any(|p| schema_uses_float(&p.schema))
            }) {
                features |= RuntimeFeatures::MATH_FMT;
            }
        }
    }

    features.close_deps()
}

fn schema_uses_buffer(schema: &crate::FfiSchema) -> bool {
    match schema {
        crate::FfiSchema::Buffer { .. } => true,
        crate::FfiSchema::Array { elem, .. } => schema_uses_buffer(elem),
        crate::FfiSchema::Option { inner, .. } => schema_uses_buffer(inner),
        crate::FfiSchema::Result { ok, err, .. } => {
            schema_uses_buffer(ok) || schema_uses_buffer(err)
        }
        crate::FfiSchema::Tuple(elems) => elems.iter().any(schema_uses_buffer),
        crate::FfiSchema::Record { fields, .. } => {
            fields.iter().any(|f| schema_uses_buffer(&f.schema))
        }
        crate::FfiSchema::Map { key, val, .. } => {
            schema_uses_buffer(key) || schema_uses_buffer(val)
        }
        crate::FfiSchema::Sum { variants, .. } => variants
            .iter()
            .any(|v| v.payloads.iter().any(schema_uses_buffer)),
        crate::FfiSchema::Callable { params, result, .. } => {
            params.iter().any(|(_, s)| schema_uses_buffer(s)) || schema_uses_buffer(result)
        }
        _ => false,
    }
}

fn schema_uses_float(schema: &crate::FfiSchema) -> bool {
    match schema {
        crate::FfiSchema::F32 { .. } | crate::FfiSchema::F64 { .. } => true,
        crate::FfiSchema::Array { elem, .. } | crate::FfiSchema::Buffer { elem } => {
            schema_uses_float(elem)
        }
        crate::FfiSchema::Option { inner, .. } => schema_uses_float(inner),
        crate::FfiSchema::Result { ok, err, .. } => schema_uses_float(ok) || schema_uses_float(err),
        crate::FfiSchema::Tuple(elems) => elems.iter().any(schema_uses_float),
        crate::FfiSchema::Record { fields, .. } => {
            fields.iter().any(|f| schema_uses_float(&f.schema))
        }
        crate::FfiSchema::Map { key, val, .. } => schema_uses_float(key) || schema_uses_float(val),
        crate::FfiSchema::Sum { variants, .. } => variants
            .iter()
            .any(|v| v.payloads.iter().any(schema_uses_float)),
        crate::FfiSchema::Callable { params, result, .. } => {
            params.iter().any(|(_, s)| schema_uses_float(s)) || schema_uses_float(result)
        }
        crate::FfiSchema::Unit
        | crate::FfiSchema::Bool
        | crate::FfiSchema::Int { .. }
        | crate::FfiSchema::Str
        | crate::FfiSchema::Bytes
        | crate::FfiSchema::Handle { .. }
        | crate::FfiSchema::OwnedHandle { .. }
        | crate::FfiSchema::LiteralUnion(_)
        | crate::FfiSchema::Opaque { .. }
        | crate::FfiSchema::Any => false,
    }
}

fn record_runtime_op(features: &mut RuntimeFeatures, target: CompileTarget, op: RuntimeOp) {
    *features |= op.feature();
    if target == CompileTarget::C
        && matches!(
            op,
            RuntimeOp::Append | RuntimeOp::F64ArrayPush | RuntimeOp::Raw64ArrayPush
        )
    {
        // Growable array pushes in `ril_core_rt.h` allocate growth slabs via `ril_arena_alloc_aligned`.
        *features |= RuntimeFeatures::ARENA;
    }
}

/// Evaluates a `@ril-section:` boolean expression (`A | B`, `A & B`, precedence `&` over `|`).
///
/// Panics immediately on an empty or unknown feature identifier so typos in embedded runtime
/// markers are caught loudly by unit tests rather than silently stripping live code.
#[allow(
    clippy::panic,
    reason = "embedded runtime @ril-section marker invariant"
)]
fn eval_section_expr(expr: &str, active: RuntimeFeatures) -> bool {
    let trimmed = expr.trim();
    assert!(!trimmed.is_empty(), "empty @ril-section feature expression");
    for or_part in trimmed.split('|') {
        let mut all_true = true;
        let mut saw_term = false;
        for and_part in or_part.split('&') {
            let name = and_part.trim();
            assert!(
                !name.is_empty(),
                "malformed @ril-section feature expression: `{trimmed}`"
            );
            saw_term = true;
            let feat = RuntimeFeatures::from_name(name).unwrap_or_else(|| {
                panic!("unknown @ril-section feature `{name}` in expression `{trimmed}`")
            });
            if feat != RuntimeFeatures::CORE && !active.contains(feat) {
                all_true = false;
            }
        }
        assert!(
            saw_term,
            "malformed @ril-section feature expression: `{trimmed}`"
        );
        if all_true {
            return true;
        }
    }
    false
}

/// Filters an embedded runtime source file by `@ril-section: <EXPR>` / `@ril-end-section` markers.
///
/// Markers must appear on their own lines (after leading whitespace) prefixed by `prefix` and
/// optionally terminated by `suffix`, e.g.:
/// - C11: `/* @ril-section: ARENA */` / `/* @ril-end-section */` (`prefix = "/*"`, `suffix = "*/"`)
/// - JS: `// @ril-section: CONC` / `// @ril-end-section` (`prefix = "//"`, `suffix = ""`)
/// - Python: `# @ril-section: NET | OS_HOST` / `# @ril-end-section` (`prefix = "#"`, `suffix = ""`)
///
/// Supports nested sections, `|` (OR), and `&` (AND). Marker lines themselves are stripped from
/// the output. Panics on unknown feature names or unbalanced section markers.
#[allow(
    clippy::panic,
    reason = "embedded runtime @ril-section marker invariant"
)]
pub fn slice_runtime_sections(
    source: &str,
    active: RuntimeFeatures,
    prefix: &str,
    suffix: &str,
) -> String {
    let mut out = String::with_capacity(source.len());
    let mut stack: Vec<bool> = Vec::new();
    let mut emitting = true;

    for (line_idx, line) in source.split_inclusive('\n').enumerate() {
        let trimmed = line.trim();
        if let Some(after_prefix) = trimmed.strip_prefix(prefix) {
            let inner = if suffix.is_empty() {
                after_prefix.trim()
            } else {
                after_prefix
                    .trim()
                    .strip_suffix(suffix)
                    .map_or("", str::trim)
            };
            if let Some(expr) = inner.strip_prefix("@ril-section:") {
                let keep = eval_section_expr(expr, active);
                stack.push(emitting);
                emitting = emitting && keep;
                continue;
            }
            if inner == "@ril-end-section" {
                emitting = stack.pop().unwrap_or_else(|| {
                    panic!("unmatched @ril-end-section at line {}", line_idx + 1)
                });
                continue;
            }
        }
        if emitting {
            out.push_str(line);
        }
    }

    assert!(
        stack.is_empty(),
        "unclosed @ril-section marker(s): {} still open at EOF",
        stack.len()
    );
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slicer_handles_or_and_nested_sections() {
        let src = "\
core1
// @ril-section: ARENA
arena_only
// @ril-section: COLLECTIONS
arena_and_col
// @ril-end-section
// @ril-end-section
// @ril-section: OS_HOST | AIO
host_or_ring
// @ril-end-section
// @ril-section: NET & ASYNC
net_and_async
// @ril-end-section
core2
";
        assert_eq!(
            slice_runtime_sections(src, RuntimeFeatures::CORE, "//", ""),
            "core1\ncore2\n"
        );
        assert_eq!(
            slice_runtime_sections(src, RuntimeFeatures::ARENA, "//", ""),
            "core1\narena_only\ncore2\n"
        );
        assert_eq!(
            slice_runtime_sections(
                src,
                RuntimeFeatures::ARENA | RuntimeFeatures::COLLECTIONS,
                "//",
                ""
            ),
            "core1\narena_only\narena_and_col\ncore2\n"
        );
        assert_eq!(
            slice_runtime_sections(src, RuntimeFeatures::AIO, "//", ""),
            "core1\nhost_or_ring\ncore2\n"
        );
        assert_eq!(
            slice_runtime_sections(src, RuntimeFeatures::NET, "//", ""),
            "core1\ncore2\n"
        );
        assert_eq!(
            slice_runtime_sections(src, RuntimeFeatures::NET | RuntimeFeatures::ASYNC, "//", ""),
            "core1\nnet_and_async\ncore2\n"
        );
    }

    #[test]
    fn slicer_handles_c_block_comments_and_python_hashes() {
        let c_src = "int a;\n/* @ril-section: TIME */\nint t;\n/* @ril-end-section */\nint b;\n";
        assert_eq!(
            slice_runtime_sections(c_src, RuntimeFeatures::CORE, "/*", "*/"),
            "int a;\nint b;\n"
        );
        assert_eq!(
            slice_runtime_sections(c_src, RuntimeFeatures::TIME, "/*", "*/"),
            "int a;\nint t;\nint b;\n"
        );

        let py_src = "a = 1\n    # @ril-section: FFI\n    b = 2\n    # @ril-end-section\nc = 3\n";
        assert_eq!(
            slice_runtime_sections(py_src, RuntimeFeatures::CORE, "#", ""),
            "a = 1\nc = 3\n"
        );
        assert_eq!(
            slice_runtime_sections(py_src, RuntimeFeatures::FFI, "#", ""),
            "a = 1\n    b = 2\nc = 3\n"
        );
    }

    #[test]
    #[should_panic(expected = "unknown @ril-section feature")]
    fn slicer_panics_on_unknown_feature() {
        let src = "// @ril-section: BOGUS\nx\n// @ril-end-section\n";
        let _ = slice_runtime_sections(src, RuntimeFeatures::CORE, "//", "");
    }

    #[test]
    #[should_panic(expected = "unclosed @ril-section")]
    fn slicer_panics_on_unclosed_section() {
        let src = "// @ril-section: ARENA\nx\n";
        let _ = slice_runtime_sections(src, RuntimeFeatures::ARENA, "//", "");
    }

    #[test]
    #[should_panic(expected = "unmatched @ril-end-section")]
    fn slicer_panics_on_unmatched_end() {
        let src = "// @ril-end-section\n";
        let _ = slice_runtime_sections(src, RuntimeFeatures::CORE, "//", "");
    }
}
