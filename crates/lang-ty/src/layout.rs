//! Unified compile-time value layout classification (`TypeLayout`) and flat zero-GC
//! stack/arena layout queries shared across `lang-ty`, `lang-access`, and `lang-mir`.

use lang_hir::DefinitionId;

use crate::{
    Adt, AdtKind, BoundExpr, FlatLayoutMeta, GenericValue, LayoutAttrs, Ty, TypeRefinement,
    TypedProgram, Value, ValueUnionMember,
};

type ActiveLayoutAdts = Vec<(DefinitionId, Vec<GenericValue>)>;

fn is_layout_cycle(active: &[(DefinitionId, Vec<GenericValue>)], adt: &Adt) -> bool {
    let mut same_def = 0usize;
    for (def_id, args) in active.iter().rev() {
        if *def_id == adt.definition {
            if *args == adt.arguments {
                return true;
            }
            same_def += 1;
            if same_def >= 8 {
                return true;
            }
        }
    }
    false
}

/// Maximum byte budget for zero-GC stack/`sret` flat composite return and local values.
pub const MAX_FLAT_SRET_BYTES: u64 = 512;

const SMALL_INT_MIN: i128 = -(1i128 << 62);
const SMALL_INT_MAX: i128 = (1i128 << 62) - 1;

const fn fits_small_int(lo: i128, hi: i128) -> bool {
    lo <= hi && lo >= SMALL_INT_MIN && hi <= SMALL_INT_MAX
}

const fn fits_machine_int64(lo: i128, hi: i128) -> bool {
    lo <= hi
        && ((lo >= 0 && hi <= u64::MAX as i128)
            || (lo >= i64::MIN as i128 && hi <= i64::MAX as i128))
}

/// Unified compile-time representation boundary for GC / Stack / Arena lowering.
///
/// Single source of truth consulted by `lang-access` (`@no(gc)` analysis) and `lang-mir`
/// (stack `sret`, arena bump allocation, and GC heap fallback).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TypeLayout {
    /// Immediate single 64-bit ABI word (`bool`, `unit`, `never`, `f32`, 63-bit `SmallInt`,
    /// pure-tag sums, unit nominals, and raw handles `Sys::Buf`/`Region`/`Atomic`/`Mutex`/`Chan`).
    /// Never requires GC tracing or heap allocation.
    ImmediateScalar,
    /// 64-bit machine scalar (`f64`, `U64`, `I64`) stored unboxed in registers, packed arrays,
    /// `Sys::Buffer<T>`, `RecordSetF64`, and C-ABI structs; requires boxing when stored as a
    /// generic tagged `Value` word.
    UnboxedScalar { byte_size: u64, byte_align: u64 },
    /// Flat non-GC composite (`Record`/`Tuple`/`Nominal`/`Sum`) with deterministic total byte
    /// budget `<= MAX_FLAT_SRET_BYTES` and zero GC-managed child pointers. Eligible for stack
    /// `sret` (`StackCompositeInit` / `StackSretBuf`) as well as `Sys::Arena` allocation.
    FlatStack {
        sret_bytes: u64,
        byte_size: u64,
        byte_align: u64,
    },
    /// Flat non-GC composite eligible for `Sys::Arena` inline bump allocation (e.g., inline
    /// `var`/`mut` fields, fixed `[N]T` arrays, or composites exceeding `MAX_FLAT_SRET_BYTES`).
    FlatArena { byte_size: u64, byte_align: u64 },
    /// Requires GC heap storage (unbounded `int`/`BigInt`, `str`, `bytes`, dynamic `[]T`,
    /// maps, closures, recursive ADTs, `ref`/`^mut` fields, or composites containing any).
    GcOnly,
    /// Contains unresolved type parameters, inference variables, or projections.
    Unknown,
}

impl TypeLayout {
    /// Returns `true` when values of this type always fit in a single immediate ABI word.
    pub const fn is_immediate_scalar(self) -> bool {
        matches!(self, Self::ImmediateScalar)
    }

    /// Returns `true` for immediate or 64-bit machine unboxed scalars (`f64`, `U64`, `I64`).
    pub const fn is_nogc_scalar(self) -> bool {
        matches!(self, Self::ImmediateScalar | Self::UnboxedScalar { .. })
    }

    /// Returns `true` when values can live on the stack (`sret`/scalar) without GC or arena.
    pub const fn is_flat_stack(self) -> bool {
        matches!(
            self,
            Self::ImmediateScalar | Self::UnboxedScalar { .. } | Self::FlatStack { .. }
        )
    }

    /// Returns `true` when values can live inline in `Sys::Arena` without GC heap pointers.
    pub const fn is_flat_arena(self) -> bool {
        matches!(
            self,
            Self::ImmediateScalar
                | Self::UnboxedScalar { .. }
                | Self::FlatStack { .. }
                | Self::FlatArena { .. }
        )
    }

    /// Returns `true` when values require GC heap storage.
    pub const fn is_gc_only(self) -> bool {
        matches!(self, Self::GcOnly)
    }

    /// Returns `true` when type parameters/inference variables prevent layout classification.
    pub const fn is_unknown(self) -> bool {
        matches!(self, Self::Unknown)
    }

    /// Returns the stack `sret` byte budget (`0` for scalars, `1..=512` for `FlatStack`,
    /// `None` for `FlatArena`, `GcOnly`, or `Unknown`).
    pub const fn sret_bytes(self) -> Option<u64> {
        match self {
            Self::ImmediateScalar | Self::UnboxedScalar { .. } => Some(0),
            Self::FlatStack { sret_bytes, .. } => Some(sret_bytes),
            Self::FlatArena { .. } | Self::GcOnly | Self::Unknown => None,
        }
    }

    /// Returns flat `(byte_size, byte_align)` when the type has a flat inline layout.
    pub const fn flat_size_align(self) -> Option<(u64, u64)> {
        match self {
            Self::UnboxedScalar {
                byte_size,
                byte_align,
            }
            | Self::FlatStack {
                byte_size,
                byte_align,
                ..
            }
            | Self::FlatArena {
                byte_size,
                byte_align,
            } => Some((byte_size, byte_align)),
            Self::ImmediateScalar | Self::GcOnly | Self::Unknown => None,
        }
    }
}

fn int_refinement_bounds(refs: &[TypeRefinement]) -> Option<(i128, i128)> {
    let mut lo = i128::MIN;
    let mut hi = i128::MAX;
    let mut bounded = false;
    for r in refs {
        match r {
            TypeRefinement::IntRange {
                lo: rlo,
                hi: rhi,
                inclusive,
            } => {
                if let Some(BoundExpr::Const(v)) = rlo {
                    lo = lo.max(*v);
                    bounded = true;
                }
                if let Some(BoundExpr::Const(v)) = rhi {
                    let bound = if *inclusive { *v } else { v.saturating_sub(1) };
                    hi = hi.min(bound);
                    bounded = true;
                }
            }
            TypeRefinement::ValueUnion(members) => {
                let mut u_lo = i128::MAX;
                let mut u_hi = i128::MIN;
                let mut all_int = !members.is_empty();
                for m in members {
                    match m {
                        ValueUnionMember::Literal(Value::Int(n))
                            if let Some(v) = num_traits::ToPrimitive::to_i128(n) =>
                        {
                            u_lo = u_lo.min(v);
                            u_hi = u_hi.max(v);
                        }
                        ValueUnionMember::IntRange {
                            lo: Some(BoundExpr::Const(rl)),
                            hi: Some(BoundExpr::Const(rh)),
                            inclusive,
                        } => {
                            u_lo = u_lo.min(*rl);
                            u_hi = u_hi.max(if *inclusive {
                                *rh
                            } else {
                                rh.saturating_sub(1)
                            });
                        }
                        _ => {
                            all_int = false;
                            break;
                        }
                    }
                }
                if all_int {
                    lo = lo.max(u_lo);
                    hi = hi.min(u_hi);
                    bounded = true;
                }
            }
            _ => {}
        }
    }
    (bounded && lo <= hi).then_some((lo, hi))
}

impl TypedProgram {
    /// Maximum byte budget for zero-GC stack/`sret` flat composite return & local values.
    pub const MAX_FLAT_SRET_BYTES: u64 = MAX_FLAT_SRET_BYTES;

    /// Classifies `ty` into its unified GC / Stack / Arena [`TypeLayout`].
    pub fn classify_layout(&self, ty: &Ty) -> TypeLayout {
        let mut active = Vec::new();
        self.classify_layout_inner(ty, &mut active)
    }

    fn classify_layout_inner(&self, ty: &Ty, active: &mut ActiveLayoutAdts) -> TypeLayout {
        match ty {
            Ty::Param(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::Unknown
            | Ty::Domain(_) => TypeLayout::Unknown,
            Ty::Unit | Ty::Never | Ty::Bool | Ty::F32 | Ty::Literal(Value::Bool(_)) => {
                TypeLayout::ImmediateScalar
            }
            Ty::F64 => TypeLayout::UnboxedScalar {
                byte_size: 8,
                byte_align: 8,
            },
            Ty::Literal(Value::Int(n)) => {
                let Some(v) = num_traits::ToPrimitive::to_i128(n) else {
                    return TypeLayout::GcOnly;
                };
                if fits_small_int(v, v) {
                    TypeLayout::ImmediateScalar
                } else if fits_machine_int64(v, v) {
                    TypeLayout::UnboxedScalar {
                        byte_size: 8,
                        byte_align: 8,
                    }
                } else {
                    TypeLayout::GcOnly
                }
            }
            Ty::Callable(sig) if sig.is_no_up() => TypeLayout::ImmediateScalar,
            Ty::Literal(_)
            | Ty::Int
            | Ty::Str
            | Ty::Bytes
            | Ty::Array(_)
            | Ty::Map(..)
            | Ty::Set(_)
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_) => TypeLayout::GcOnly,
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    let Some((lo, hi)) = int_refinement_bounds(refs) else {
                        return TypeLayout::GcOnly;
                    };
                    if fits_small_int(lo, hi) {
                        TypeLayout::ImmediateScalar
                    } else if fits_machine_int64(lo, hi) {
                        TypeLayout::UnboxedScalar {
                            byte_size: 8,
                            byte_align: 8,
                        }
                    } else {
                        TypeLayout::GcOnly
                    }
                } else if matches!(base.as_ref(), Ty::Array(_)) {
                    match self.flat_arena_layout_info(ty) {
                        None => TypeLayout::Unknown,
                        Some(None) => TypeLayout::GcOnly,
                        Some(Some((byte_size, byte_align))) => TypeLayout::FlatArena {
                            byte_size,
                            byte_align,
                        },
                    }
                } else {
                    self.classify_layout_inner(base, active)
                }
            }
            Ty::Adt(adt) if adt.kind == AdtKind::Nominal => {
                if is_layout_cycle(active, adt) {
                    return TypeLayout::GcOnly;
                }
                if self.hir.unit_constructor(adt.definition) {
                    return TypeLayout::ImmediateScalar;
                }
                let Some(rep) = self.nominal_layout(adt) else {
                    return match self
                        .imported
                        .type_meta
                        .get(&adt.definition)
                        .and_then(|m| m.flat_layout)
                    {
                        Some(FlatLayoutMeta::Fixed {
                            immediate_scalar: true,
                            ..
                        }) => TypeLayout::ImmediateScalar,
                        Some(FlatLayoutMeta::Fixed {
                            size,
                            align,
                            sret_bytes: Some(0),
                            ..
                        }) => TypeLayout::UnboxedScalar {
                            byte_size: size,
                            byte_align: align,
                        },
                        Some(FlatLayoutMeta::Fixed {
                            size,
                            align,
                            sret_bytes: Some(sret_bytes),
                            ..
                        }) => TypeLayout::FlatStack {
                            sret_bytes,
                            byte_size: size,
                            byte_align: align,
                        },
                        Some(FlatLayoutMeta::Fixed {
                            size,
                            align,
                            sret_bytes: None,
                            ..
                        }) => TypeLayout::FlatArena {
                            byte_size: size,
                            byte_align: align,
                        },
                        Some(FlatLayoutMeta::NotFlat) | None => TypeLayout::GcOnly,
                    };
                };
                active.push((adt.definition, adt.arguments.clone()));
                let inner = self.classify_layout_inner(&rep, active);
                active.pop();
                inner
            }
            Ty::Adt(adt) if self.is_pure_tag_sum_adt(adt) => TypeLayout::ImmediateScalar,
            Ty::Tuple(items) if items.is_empty() => TypeLayout::ImmediateScalar,
            Ty::Tuple(_) | Ty::Record(..) | Ty::Adt(_) => match self.flat_arena_layout_info(ty) {
                None => TypeLayout::Unknown,
                Some(None) => TypeLayout::GcOnly,
                Some(Some((byte_size, byte_align))) => match self.flat_sret_bytes(ty) {
                    Some(0) => TypeLayout::ImmediateScalar,
                    Some(sret_bytes) => TypeLayout::FlatStack {
                        sret_bytes,
                        byte_size,
                        byte_align,
                    },
                    None => TypeLayout::FlatArena {
                        byte_size,
                        byte_align,
                    },
                },
            },
        }
    }

    /// Returns `true` iff `ty` is represented inline as a single 64-bit word
    /// (including unboxed `f64`, `U64`, `I64`) with zero child heap allocations.
    pub fn is_immediate_nogc_scalar(&self, ty: &Ty) -> bool {
        let mut active = Vec::new();
        self.is_immediate_nogc_scalar_inner(ty, &mut active)
    }

    fn int_refinements_fit_machine_int(refs: &[TypeRefinement]) -> bool {
        int_refinement_bounds(refs).is_some_and(|(lo, hi)| fits_machine_int64(lo, hi))
    }

    fn is_immediate_nogc_scalar_inner(&self, ty: &Ty, active: &mut ActiveLayoutAdts) -> bool {
        match ty {
            Ty::Bool | Ty::Unit | Ty::Never | Ty::F32 | Ty::F64 => true,
            Ty::Callable(sig) if sig.is_no_up() => true,
            Ty::Literal(Value::Bool(_)) => true,
            Ty::Literal(Value::Int(n)) => {
                num_traits::ToPrimitive::to_i128(n).is_some_and(|v| fits_machine_int64(v, v))
            }
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    Self::int_refinements_fit_machine_int(refs)
                } else {
                    self.is_immediate_nogc_scalar_inner(base, active)
                }
            }
            Ty::Adt(adt) => {
                if is_layout_cycle(active, adt) {
                    return false;
                }
                match adt.kind {
                    AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition) {
                            return true;
                        }
                        if let Some(rep) = self.nominal_layout(adt) {
                            active.push((adt.definition, adt.arguments.clone()));
                            let ok = self.is_immediate_nogc_scalar_inner(&rep, active);
                            active.pop();
                            ok
                        } else {
                            matches!(
                                self.imported
                                    .type_meta
                                    .get(&adt.definition)
                                    .and_then(|m| m.flat_layout),
                                Some(FlatLayoutMeta::Fixed {
                                    immediate_scalar: true,
                                    ..
                                })
                            )
                        }
                    }
                    AdtKind::Sum => self.is_pure_tag_sum_adt(adt),
                }
            }
            _ => false,
        }
    }

    /// Returns the total byte budget required to store `ty` as a flat zero-GC stack/`sret`
    /// value graph (`Some(0)` for immediate 64-bit scalars/unit tags; `Some(1..=512)` for flat
    /// `Record`/`Tuple`/`Nominal`/`Sum` graphs; `None` for non-flat types, unbounded `int`,
    /// recursive ADTs, unresolved type params, or composites exceeding `MAX_FLAT_SRET_BYTES`).
    pub fn flat_sret_bytes(&self, ty: &Ty) -> Option<u64> {
        self.flat_return_bytes(ty, true)
    }

    /// Parallel thunks return a tagged word even for an f64. Its box must
    /// survive the worker stack frame just like a nested tuple member.
    pub fn branch_sret_bytes(&self, ty: &Ty) -> Option<u64> {
        self.flat_return_bytes(ty, false)
    }

    fn flat_return_bytes(&self, ty: &Ty, unboxed_f64: bool) -> Option<u64> {
        let mut active = Vec::new();
        let bytes = self.flat_sret_bytes_inner(ty, unboxed_f64, false, &mut active)?;
        (bytes <= Self::MAX_FLAT_SRET_BYTES).then_some(bytes)
    }

    /// Variant of [`Self::flat_sret_bytes`] for MIR lowering inside functions already proved
    /// `@no(gc)` (`StrictFlat`), where refined/symbolic `int` (e.g. `0..=n`) and static `str`/`bytes`
    /// are guaranteed 64-bit immediate words (`0` nested child bytes).
    pub fn strict_flat_sret_bytes(&self, ty: &Ty) -> Option<u64> {
        let mut active = Vec::new();
        let bytes = self.flat_sret_bytes_inner(ty, true, true, &mut active)?;
        (bytes <= Self::MAX_FLAT_SRET_BYTES).then_some(bytes)
    }

    /// Returns a 64-bit bitmask for the fields of a flat composite (`Record`, `Tuple`, or
    /// `Sum` variant payload) where bit `i` is `1` iff field `i` may hold a nested flat
    /// composite pointer (non-immediate scalar).
    pub fn flat_field_ptr_mask<'a>(&self, field_tys: impl Iterator<Item = &'a Ty>) -> u64 {
        let mut mask = 0u64;
        for (i, fty) in field_tys.enumerate().take(64) {
            if !self.is_immediate_nogc_scalar(fty) {
                mask |= 1u64 << i;
            }
        }
        mask
    }

    /// Returns `Some(true)` iff `ty` occupies non-zero nested flat storage inside a parent
    /// `StackCompositeInit` (`allow_unboxed_f64 = true` for `Record`, `false` for `Tuple`/`Tag`),
    /// `Some(false)` iff `ty` is stored inline with zero child bytes (exact parity with
    /// `flat_sret_bytes`), or `None` when the type is non-flat or unresolved.
    pub fn flat_field_may_be_nested_ptr(&self, ty: &Ty, allow_unboxed_f64: bool) -> Option<bool> {
        if matches!(ty.erased_base(), Ty::Int | Ty::Str | Ty::Bytes) {
            return Some(false);
        }
        let mut active = Vec::new();
        self.flat_sret_bytes_inner(ty, allow_unboxed_f64, false, &mut active)
            .map(|bytes| bytes > 0)
    }

    fn flat_sret_bytes_inner(
        &self,
        ty: &Ty,
        allow_unboxed_f64: bool,
        allow_strict_immediates: bool,
        active: &mut ActiveLayoutAdts,
    ) -> Option<u64> {
        match ty {
            Ty::Callable(sig) if sig.is_no_up() => Some(0),
            Ty::Int | Ty::Str | Ty::Bytes if allow_strict_immediates => Some(0),
            Ty::Param(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::Unknown
            | Ty::Domain(_)
            | Ty::Int
            | Ty::Str
            | Ty::Bytes
            | Ty::Array(_)
            | Ty::Map(..)
            | Ty::Set(_)
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_) => None,
            Ty::Unit | Ty::Never | Ty::Bool | Ty::F32 => Some(0),
            Ty::F64 => Some(if allow_unboxed_f64 { 0 } else { 24 }),
            Ty::Literal(Value::Bool(_)) => Some(0),
            Ty::Literal(Value::Int(n)) => num_traits::ToPrimitive::to_i128(n)
                .filter(|v| fits_small_int(*v, *v))
                .map(|_| 0),
            Ty::Literal(_) => None,
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    (allow_strict_immediates || self.is_immediate_nogc_scalar(ty)).then_some(0)
                } else {
                    let _ = refs;
                    self.flat_sret_bytes_inner(
                        base,
                        allow_unboxed_f64,
                        allow_strict_immediates,
                        active,
                    )
                }
            }
            Ty::Tuple(items) => {
                if items.is_empty() {
                    return Some(0);
                }
                if items.len() > 64
                    || items
                        .iter()
                        .any(|m| m.mode.mode != lang_syntax::syntax::Mode::Plain || m.mode.variable)
                {
                    return None;
                }
                let mut child_sum = 0u64;
                let mut has_nested = false;
                for m in items {
                    let c =
                        self.flat_sret_bytes_inner(&m.ty, false, allow_strict_immediates, active)?;
                    if c > 0 {
                        has_nested = true;
                        child_sum = child_sum.checked_add(c)?;
                    }
                }
                let hdr = if has_nested { 32u64 } else { 24u64 };
                hdr.checked_add((items.len() as u64).checked_mul(8)?)?
                    .checked_add(child_sum)
            }
            Ty::Record(fields, open) => {
                if *open
                    || fields.len() > 64
                    || fields
                        .values()
                        .any(|m| m.mode.mode != lang_syntax::syntax::Mode::Plain)
                {
                    return None;
                }
                let mut child_sum = 0u64;
                let mut has_nested = false;
                for m in fields.values() {
                    // Record stores `f64` fields unboxed (`RecordSetF64`), so `allow_unboxed_f64 = true`.
                    let c =
                        self.flat_sret_bytes_inner(&m.ty, true, allow_strict_immediates, active)?;
                    if c > 0 {
                        has_nested = true;
                        child_sum = child_sum.checked_add(c)?;
                    }
                }
                let hdr = if has_nested { 32u64 } else { 24u64 };
                hdr.checked_add((fields.len() as u64).checked_mul(8)?)?
                    .checked_add(child_sum)
            }
            Ty::Adt(adt) => {
                if is_layout_cycle(active, adt) {
                    return None;
                }
                match adt.kind {
                    AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition) {
                            return Some(0);
                        }
                        let Some(rep) = self.nominal_layout(adt) else {
                            return match self
                                .imported
                                .type_meta
                                .get(&adt.definition)
                                .and_then(|m| m.flat_layout)
                            {
                                Some(FlatLayoutMeta::Fixed { sret_bytes, .. }) => sret_bytes,
                                Some(FlatLayoutMeta::NotFlat) | None => None,
                            };
                        };
                        active.push((adt.definition, adt.arguments.clone()));
                        let res = self.flat_sret_bytes_inner(
                            &rep,
                            allow_unboxed_f64,
                            allow_strict_immediates,
                            active,
                        );
                        active.pop();
                        res
                    }
                    AdtKind::Sum => {
                        if self.is_pure_tag_sum_adt(adt) {
                            return Some(0);
                        }
                        let Some(variants) = self.sum_variants_instantiated(adt) else {
                            return match self
                                .imported
                                .type_meta
                                .get(&adt.definition)
                                .and_then(|m| m.flat_layout)
                            {
                                Some(FlatLayoutMeta::Fixed { sret_bytes, .. }) => sret_bytes,
                                Some(FlatLayoutMeta::NotFlat) | None => None,
                            };
                        };
                        if self.sum_variant_modes_ref(adt).is_some_and(|vs| {
                            vs.iter().any(|(k, ms)| {
                                variants.contains_key(k)
                                    && ms.iter().any(|m| {
                                        m.mode != lang_syntax::syntax::Mode::Plain || m.variable
                                    })
                            })
                        }) {
                            return None;
                        }
                        active.push((adt.definition, adt.arguments.clone()));
                        let mut max_bytes = 0u64;
                        for payload_tys in variants.values() {
                            if payload_tys.is_empty() {
                                continue;
                            }
                            if payload_tys.len() > 64 {
                                active.pop();
                                return None;
                            }
                            let mut child_sum = 0u64;
                            let mut has_nested = false;
                            for pt in payload_tys {
                                let Some(c) = self.flat_sret_bytes_inner(
                                    pt,
                                    false,
                                    allow_strict_immediates,
                                    active,
                                ) else {
                                    active.pop();
                                    return None;
                                };
                                if c > 0 {
                                    has_nested = true;
                                    child_sum = match child_sum.checked_add(c) {
                                        Some(v) => v,
                                        None => {
                                            active.pop();
                                            return None;
                                        }
                                    };
                                }
                            }
                            let node = match payload_tys.len() {
                                1 => 24u64,
                                2 => 32u64,
                                n => 24u64 + (n as u64) * 8,
                            };
                            let prefix = if has_nested { 8u64 } else { 0u64 };
                            let Some(total) = prefix
                                .checked_add(node)
                                .and_then(|v| v.checked_add(child_sum))
                            else {
                                active.pop();
                                return None;
                            };
                            max_bytes = max_bytes.max(total);
                        }
                        active.pop();
                        Some(max_bytes)
                    }
                }
            }
        }
    }

    /// Computes `(byte_size, byte_align)` if `ty` has a deterministic zero-GC flat value/inline
    /// layout, or `Some(None)` if `ty` is non-flat (GC-allocated / dynamic / recursive), or
    /// `None` if `ty` contains unresolved type parameters or inference variables.
    pub fn flat_layout_info(&self, ty: &Ty) -> Option<Option<(u64, u64)>> {
        let mut active: ActiveLayoutAdts = Vec::new();
        self.flat_layout_info_inner(ty, &mut active)
    }

    pub fn is_flat_nogc_layout(&self, ty: &Ty) -> Option<bool> {
        self.flat_layout_info(ty).map(|opt| opt.is_some())
    }

    /// Computes `(byte_size, byte_align)` for `ty` including inline `var`/`mut` flat fields
    /// permitted inside `Sys::Arena` and nominal records.
    pub fn flat_arena_layout_info(&self, ty: &Ty) -> Option<Option<(u64, u64)>> {
        let mut active = Vec::new();
        self.flat_layout_info_inner_nominal_rep(ty, None, LayoutAttrs::default(), &mut active)
    }

    /// Returns `Some(true)` if `ty` (including a record literal with inline `var`/`mut` flat fields,
    /// such as a nominal constructor's payload) can be allocated inline inside `Sys::Arena`.
    pub fn is_flat_arena_layout(&self, ty: &Ty) -> Option<bool> {
        self.flat_arena_layout_info(ty).map(|opt| opt.is_some())
    }

    fn int_refinement_fits_machine_width(refs: &[TypeRefinement]) -> Option<(u64, u64)> {
        let (lo, hi) = int_refinement_bounds(refs)?;
        if (lo >= 0 && hi <= u8::MAX as i128) || (lo >= i8::MIN as i128 && hi <= i8::MAX as i128) {
            Some((1, 1))
        } else if (lo >= 0 && hi <= u16::MAX as i128)
            || (lo >= i16::MIN as i128 && hi <= i16::MAX as i128)
        {
            Some((2, 2))
        } else if (lo >= 0 && hi <= u32::MAX as i128)
            || (lo >= i32::MIN as i128 && hi <= i32::MAX as i128)
        {
            Some((4, 4))
        } else if (lo >= i64::MIN as i128 && hi <= i64::MAX as i128)
            || (lo >= 0 && hi <= u64::MAX as i128)
        {
            Some((8, 8))
        } else {
            None
        }
    }

    fn array_const_len(refs: &[TypeRefinement]) -> Option<u64> {
        for r in refs {
            if let TypeRefinement::ArrayLen {
                lo: Some(BoundExpr::Const(lo)),
                hi: Some(BoundExpr::Const(hi)),
                inclusive,
            } = r
            {
                let hi_inc = if *inclusive {
                    *hi
                } else {
                    hi.saturating_sub(1)
                };
                if *lo == hi_inc && *lo >= 0 {
                    return u64::try_from(*lo).ok();
                }
            }
        }
        None
    }

    pub(crate) fn align_up(offset: u64, align: u64) -> Option<u64> {
        let a = align.max(1);
        offset.checked_add(a - 1).map(|v| (v / a) * a)
    }

    pub(crate) fn apply_layout_attrs(
        size: u64,
        align: u64,
        attrs: LayoutAttrs,
    ) -> Option<(u64, u64)> {
        let mut final_align = if attrs.is_packed { 1 } else { align.max(1) };
        if let Some(ma) = attrs.min_align {
            final_align = final_align.max(ma);
        }
        let total = Self::align_up(size, final_align)?;
        Some((total, final_align))
    }

    fn flat_fields_layout<'a>(
        &self,
        tys: impl Iterator<Item = &'a Ty>,
        attrs: LayoutAttrs,
        active: &mut ActiveLayoutAdts,
    ) -> Option<Option<(u64, u64)>> {
        let mut size = 0u64;
        let mut max_align = 1u64;
        for fty in tys {
            let Some((fsz, fal)) = self.flat_layout_info_inner(fty, active)? else {
                return Some(None);
            };
            let eff_align = if attrs.is_packed { 1 } else { fal.max(1) };
            max_align = max_align.max(eff_align);
            let Some(aligned) = Self::align_up(size, eff_align) else {
                return Some(None);
            };
            let Some(next) = aligned.checked_add(fsz) else {
                return Some(None);
            };
            size = next;
        }
        Some(Self::apply_layout_attrs(size, max_align, attrs))
    }

    fn flat_layout_info_inner(
        &self,
        ty: &Ty,
        active: &mut ActiveLayoutAdts,
    ) -> Option<Option<(u64, u64)>> {
        match ty {
            Ty::Param(_)
            | Ty::Infer(_)
            | Ty::Projection(..)
            | Ty::Computed(_)
            | Ty::Unknown
            | Ty::Domain(_) => None,
            Ty::Unit | Ty::Never => Some(Some((0, 1))),
            Ty::Bool => Some(Some((1, 1))),
            Ty::F32 => Some(Some((4, 4))),
            Ty::F64 => Some(Some((8, 8))),
            Ty::Literal(lit) => match lit {
                Value::Bool(_) => Some(Some((1, 1))),
                Value::Int(n) => {
                    if let Some(v) = num_traits::ToPrimitive::to_i128(n) {
                        if (0..=u8::MAX as i128).contains(&v)
                            || (i8::MIN as i128..=i8::MAX as i128).contains(&v)
                        {
                            Some(Some((1, 1)))
                        } else if (0..=u16::MAX as i128).contains(&v)
                            || (i16::MIN as i128..=i16::MAX as i128).contains(&v)
                        {
                            Some(Some((2, 2)))
                        } else if (0..=u32::MAX as i128).contains(&v)
                            || (i32::MIN as i128..=i32::MAX as i128).contains(&v)
                        {
                            Some(Some((4, 4)))
                        } else if (i64::MIN as i128..=i64::MAX as i128).contains(&v)
                            || (0..=u64::MAX as i128).contains(&v)
                        {
                            Some(Some((8, 8)))
                        } else {
                            Some(None)
                        }
                    } else {
                        Some(None)
                    }
                }
                _ => Some(None),
            },
            Ty::Callable(sig) if sig.is_no_up() => Some(Some((8, 8))),
            Ty::Int
            | Ty::Str
            | Ty::Bytes
            | Ty::Map(..)
            | Ty::Set(_)
            | Ty::Callable(_)
            | Ty::TypeFn { .. }
            | Ty::TypeValue(_)
            | Ty::Fragment(..)
            | Ty::SumSpec(_)
            | Ty::Entity(_) => Some(None),
            Ty::Refined(base, refs) => {
                if matches!(base.as_ref(), Ty::Int) {
                    return Some(Self::int_refinement_fits_machine_width(refs));
                }
                if let Ty::Array(elem) = base.as_ref() {
                    if elem.mode.mode != lang_syntax::syntax::Mode::Plain || elem.mode.variable {
                        return Some(None);
                    }
                    let Some(cap) = Self::array_const_len(refs) else {
                        return Some(None);
                    };
                    let Some((esz, eal)) = self.flat_layout_info_inner(&elem.ty, active)? else {
                        return Some(None);
                    };
                    let Some(stride) = Self::align_up(esz, eal) else {
                        return Some(None);
                    };
                    let Some(total) = stride.checked_mul(cap) else {
                        return Some(None);
                    };
                    return Some(Some((total, eal)));
                }
                self.flat_layout_info_inner(base, active)
            }
            Ty::Array(_) => Some(None),
            Ty::Tuple(items) => {
                if items.is_empty() {
                    return Some(Some((0, 1)));
                }
                if items.iter().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                    )
                }) {
                    return Some(None);
                }
                self.flat_fields_layout(items.iter().map(|m| &m.ty), LayoutAttrs::default(), active)
            }
            Ty::Record(fields, open) => {
                if *open
                    || fields.values().any(|m| {
                        matches!(
                            m.mode.mode,
                            lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                        )
                    })
                {
                    return Some(None);
                }
                self.flat_fields_layout(
                    fields.values().map(|m| &m.ty),
                    LayoutAttrs::default(),
                    active,
                )
            }
            Ty::Adt(adt) => {
                if is_layout_cycle(active, adt) {
                    return Some(None);
                }
                let attrs = self.layout_attrs(adt.definition);
                match adt.kind {
                    AdtKind::Nominal => {
                        if self.hir.unit_constructor(adt.definition) {
                            return Some(Self::apply_layout_attrs(0, 1, attrs));
                        }
                        if let Some(rep) = self.nominal_layout(adt) {
                            active.push((adt.definition, adt.arguments.clone()));
                            let res = self.flat_layout_info_inner_nominal_rep(
                                &rep,
                                Some(adt.definition),
                                attrs,
                                active,
                            );
                            active.pop();
                            res
                        } else {
                            match self
                                .imported
                                .type_meta
                                .get(&adt.definition)
                                .and_then(|m| m.flat_layout)
                            {
                                Some(FlatLayoutMeta::Fixed { size, align, .. }) => {
                                    Some(Some((size, align)))
                                }
                                Some(FlatLayoutMeta::NotFlat) | None => Some(None),
                            }
                        }
                    }
                    AdtKind::Sum => {
                        if self.is_pure_tag_sum_adt(adt) {
                            let n = self.sum_variants_ref(adt).map_or(1, |v| v.len());
                            let base = if n <= 256 { (1, 1) } else { (2, 2) };
                            return Some(Self::apply_layout_attrs(base.0, base.1, attrs));
                        }
                        let Some(variants) = self.sum_variants_instantiated(adt) else {
                            return match self
                                .imported
                                .type_meta
                                .get(&adt.definition)
                                .and_then(|m| m.flat_layout)
                            {
                                Some(FlatLayoutMeta::Fixed { size, align, .. }) => {
                                    Some(Some((size, align)))
                                }
                                Some(FlatLayoutMeta::NotFlat) | None => Some(None),
                            };
                        };
                        if self.sum_variant_modes_ref(adt).is_some_and(|vs| {
                            vs.iter().any(|(k, ms)| {
                                variants.contains_key(k)
                                    && ms.iter().any(|m| {
                                        matches!(
                                            m.mode,
                                            lang_syntax::syntax::Mode::Ref
                                                | lang_syntax::syntax::Mode::Shared
                                        )
                                    })
                            })
                        }) {
                            return Some(None);
                        }
                        active.push((adt.definition, adt.arguments.clone()));
                        let tag_sz = if variants.len() <= 256 { 1u64 } else { 2u64 };
                        let mut max_payload_sz = 0u64;
                        let mut max_align = if attrs.is_packed { 1 } else { tag_sz };
                        for payloads in variants.values() {
                            match self.flat_fields_layout(payloads.iter(), attrs, active) {
                                None => {
                                    active.pop();
                                    return None;
                                }
                                Some(None) => {
                                    active.pop();
                                    return Some(None);
                                }
                                Some(Some((psz, pal))) => {
                                    max_payload_sz = max_payload_sz.max(psz);
                                    max_align = max_align.max(pal);
                                }
                            }
                        }
                        active.pop();
                        let payload_align = if attrs.is_packed { 1 } else { max_align };
                        let Some(payload_off) = Self::align_up(tag_sz, payload_align) else {
                            return Some(None);
                        };
                        let Some(raw_total) = payload_off.checked_add(max_payload_sz) else {
                            return Some(None);
                        };
                        Some(Self::apply_layout_attrs(raw_total, max_align, attrs))
                    }
                }
            }
        }
    }

    fn flat_layout_info_inner_nominal_rep(
        &self,
        rep: &Ty,
        adt_def: Option<DefinitionId>,
        attrs: LayoutAttrs,
        active: &mut ActiveLayoutAdts,
    ) -> Option<Option<(u64, u64)>> {
        // Inside a nominal record like `FrameBuf(.{ sub mut data: [256]U8, sub var len: U32 = 0 })`
        // or `Sys::Buf<T>(sub .{ ptr: I64, len: I64 })`, `var` / `mut` on inline flat fields does
        // not require GC indirection (only `ref` / `^mut` live references forbid flat inline layout).
        match rep {
            Ty::Record(fields, false) => {
                if fields.values().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                    )
                }) {
                    return Some(None);
                }
                if attrs.is_c
                    && let Some(def_id) = adt_def
                    && let Some(order) = self.adt_decl_field_order(def_id)
                {
                    let ordered: Vec<&Ty> = order
                        .iter()
                        .filter_map(|k| fields.get(k).map(|m| &m.ty))
                        .collect();
                    if ordered.len() == fields.len() {
                        return self.flat_fields_layout(ordered.into_iter(), attrs, active);
                    }
                }
                self.flat_fields_layout(fields.values().map(|m| &m.ty), attrs, active)
            }
            Ty::Tuple(items) => {
                if items.iter().any(|m| {
                    matches!(
                        m.mode.mode,
                        lang_syntax::syntax::Mode::Ref | lang_syntax::syntax::Mode::Shared
                    )
                }) {
                    return Some(None);
                }
                self.flat_fields_layout(items.iter().map(|m| &m.ty), attrs, active)
            }
            other => {
                let Some((sz, al)) = self.flat_layout_info_inner(other, active)? else {
                    return Some(None);
                };
                Some(Self::apply_layout_attrs(sz, al, attrs))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use lang_source::span::{FileId, SourceFile};
    use lang_syntax::{lexer, parser};

    use super::*;

    fn typecheck_snippet(src: &str) -> TypedProgram {
        let path = PathBuf::from("pkg/main.ril");
        let file_id = FileId::from_path(&path);
        let source = SourceFile::from_bytes(file_id, path, src.as_bytes()).expect("source");
        let tokens = lexer::lex(&source).expect("lex");
        let ast = parser::parse(&source, &tokens, parser::FileKind::Executable).expect("parse");
        let hir_file = lang_hir::File::new(source, parser::FileKind::Executable, ast, tokens);
        let hir = lang_hir::lower(vec![hir_file], file_id).expect("hir");
        crate::check(hir, None).expect("typecheck")
    }

    #[test]
    fn classify_layout_closes_unbounded_int_hole_and_distinguishes_boundaries() {
        let prog = typecheck_snippet(
            r#"
use std/core::(U32, U64)
type ScalarFields = .{ a: int, b |> U32, c |> U64, d: f64 }
type FlatRec = .{ x |> U32, y: f64 }
type BigIntRec = .{ x: int, y |> U32 }
type StrRec = .{ s: str }
type FixedArrRec = .{ buf: [16]U32 }
fn probe(
    s: ScalarFields,
    e: FlatRec,
    f: BigIntRec,
    g: StrRec,
    h: FixedArrRec,
) -> () {
    let _ = (s, e, f, g, h)
}
fn main() -> () { () }
"#,
        );
        let probe_id = prog
            .hir
            .definitions()
            .find(|(_, def)| {
                !prog.hir.is_stdlib_file(def.name.span.file) && def.name.value == "probe"
            })
            .map(|(id, _)| id)
            .expect("probe fn");
        let params = &prog
            .callables
            .get(&probe_id)
            .expect("probe callable")
            .parameters;
        let [p_s, p_e, p_f, p_g, p_h] = params.as_slice() else {
            panic!("expected 5 params, got {}", params.len());
        };
        let Ty::Record(scalar_fields, false) = &p_s.ty else {
            panic!("expected ScalarFields record, got {:?}", p_s.ty);
        };
        let a_ty = &scalar_fields.get("a").expect("a").ty;
        let b_ty = &scalar_fields.get("b").expect("b").ty;
        let c_ty = &scalar_fields.get("c").expect("c").ty;
        let d_ty = &scalar_fields.get("d").expect("d").ty;
        let e_ty = &p_e.ty;
        let f_ty = &p_f.ty;
        let g_ty = &p_g.ty;
        let h_ty = &p_h.ty;

        assert_eq!(prog.classify_layout(a_ty), TypeLayout::GcOnly);
        assert_eq!(prog.flat_sret_bytes(a_ty), None);

        assert_eq!(prog.classify_layout(b_ty), TypeLayout::ImmediateScalar);
        assert_eq!(prog.flat_sret_bytes(b_ty), Some(0));

        assert_eq!(
            prog.classify_layout(c_ty),
            TypeLayout::UnboxedScalar {
                byte_size: 8,
                byte_align: 8
            }
        );
        assert_eq!(
            prog.classify_layout(d_ty),
            TypeLayout::UnboxedScalar {
                byte_size: 8,
                byte_align: 8
            }
        );

        assert!(matches!(
            prog.classify_layout(e_ty),
            TypeLayout::FlatStack { sret_bytes, .. } if sret_bytes > 0
        ));
        assert!(prog.flat_sret_bytes(e_ty).is_some_and(|b| b > 0));

        assert_eq!(prog.classify_layout(f_ty), TypeLayout::GcOnly);
        assert_eq!(prog.flat_sret_bytes(f_ty), None);

        assert_eq!(prog.classify_layout(g_ty), TypeLayout::GcOnly);
        assert_eq!(prog.flat_sret_bytes(g_ty), None);

        assert!(matches!(
            prog.classify_layout(h_ty),
            TypeLayout::FlatArena {
                byte_size: 64,
                byte_align: 4
            }
        ));
        assert_eq!(prog.flat_sret_bytes(h_ty), None);

        assert_eq!(prog.classify_layout(&Ty::Unknown), TypeLayout::Unknown);
    }
}
