use std::{collections::HashSet, sync::Arc};

use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{Mode, StmtKind};

use crate::display::mismatch_types;
use crate::{Adt, AdtKind, Callable, GenericValue, Member, MemberMode, Ty, env::Phase};

use super::{Checker, Env};

impl Checker<'_> {
    pub(crate) fn fits(&mut self, env: &Env, actual: &Ty, expected: &Ty) -> bool {
        self.fits_with_coercion(env, actual, expected, true)
    }

    pub(crate) fn fits_nested(&mut self, env: &Env, actual: &Ty, expected: &Ty) -> bool {
        self.fits_with_coercion(env, actual, expected, false)
    }

    fn fits_with_coercion(
        &mut self,
        env: &Env,
        actual: &Ty,
        expected: &Ty,
        allow_via_coercion: bool,
    ) -> bool {
        let actual = self.normalize(actual);
        let expected = self.normalize(expected);
        if actual == expected || matches!(actual, Ty::Unknown) || matches!(expected, Ty::Unknown) {
            return true;
        }
        if actual == Ty::Never {
            if let Ty::Infer(var) = expected {
                self.infer.never_unified.insert(var);
            }
            return true;
        }
        match (&actual, &expected) {
            (Ty::Infer(var), Ty::Domain(dom)) if self.is_float_infer(*var) => {
                if dom.len() == 1
                    && let Some(only) = dom.first()
                {
                    let Some(target) = self.resolve_float_infer_target(env, only) else {
                        return false;
                    };
                    self.bind_variable(*var, &target)
                } else {
                    dom.iter()
                        .any(|m| matches!(self.normalize(m).erased_base(), Ty::F32 | Ty::F64))
                }
            }
            (Ty::Infer(_), Ty::Domain(_)) => false,
            (Ty::Infer(var), _) if self.is_float_infer(*var) => {
                let Some(target) = self.resolve_float_infer_target(env, &expected) else {
                    return false;
                };
                if let Ty::Infer(other) = target {
                    self.infer.float_infers.insert(other);
                }
                self.bind_variable(*var, &target)
            }
            (_, Ty::Infer(var)) if self.is_float_infer(*var) => {
                let Some(target) = self.resolve_float_infer_target(env, &actual) else {
                    return false;
                };
                if let Ty::Infer(other) = target {
                    self.infer.float_infers.insert(other);
                }
                self.bind_variable(*var, &target)
            }
            (Ty::Infer(var), ty) | (ty, Ty::Infer(var))
                if allow_via_coercion
                    && self.infer.arithmetic_infers.contains(var)
                    && matches!(ty, Ty::Refined(..) | Ty::Literal(_)) =>
            {
                self.bind_variable(*var, &ty.erased_base())
            }
            (Ty::Infer(var), _) => self.bind_variable(*var, &expected),
            (_, Ty::Infer(var)) => self.bind_variable(*var, &actual),
            (Ty::Literal(a), Ty::Literal(b)) => a == b,
            (Ty::Literal(a), _) => {
                self.fits_with_coercion(env, &Ty::literal_base(a), &expected, allow_via_coercion)
            }
            (_, Ty::Literal(b)) => {
                self.fits_with_coercion(env, &actual, &Ty::literal_base(b), allow_via_coercion)
            }
            (Ty::Refined(a_base, _), Ty::Refined(b_base, _)) => {
                self.fits_with_coercion(env, a_base, b_base, allow_via_coercion)
            }
            (Ty::Refined(a_base, _), _) => {
                self.fits_with_coercion(env, a_base, &expected, allow_via_coercion)
            }
            (_, Ty::Refined(b_base, _)) => {
                self.fits_with_coercion(env, &actual, b_base, allow_via_coercion)
            }
            (Ty::Param(id), Ty::Domain(b)) => {
                if let Some(GenericValue::Type(bound)) = env.generics.values.get(id)
                    && bound != &actual
                {
                    self.fits_with_coercion(env, bound, &expected, allow_via_coercion)
                } else {
                    env.generics.domains.get(id).is_some_and(|dom| {
                        !dom.is_empty()
                            && dom.iter().all(|x| {
                                b.iter()
                                    .any(|y| self.fits_with_coercion(env, x, y, allow_via_coercion))
                            })
                    })
                }
            }
            (Ty::Param(id), _) => env
                .generics
                .values
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| {
                    found != &actual
                        && self.fits_with_coercion(env, found, &expected, allow_via_coercion)
                }),
            (_, Ty::Param(id)) => env
                .generics
                .values
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| {
                    found != &expected
                        && self.fits_with_coercion(env, &actual, found, allow_via_coercion)
                }),
            (Ty::TypeValue(Some(a)), Ty::TypeValue(Some(b))) => {
                self.equiv(env, a, b) && self.normalize(a) == self.normalize(b)
            }
            (Ty::TypeValue(Some(_)), Ty::TypeValue(None)) => true,
            (Ty::Fragment(..), Ty::Fragment(..)) => self.equiv(env, &actual, &expected),
            (Ty::Entity(Some(a)), Ty::Entity(Some(b))) => a == b,
            (Ty::Entity(_), Ty::Entity(None)) => true,
            (Ty::Domain(a), Ty::Domain(b)) => a.iter().all(|x| {
                b.iter()
                    .any(|y| self.fits_with_coercion(env, x, y, allow_via_coercion))
            }),
            (_, Ty::Domain(b)) => b
                .iter()
                .any(|y| self.fits_with_coercion(env, &actual, y, allow_via_coercion)),
            (Ty::Array(a), Ty::Array(b)) => self.member_fits(env, a, b, true),
            (Ty::Map(ak, a), Ty::Map(bk, b)) => {
                self.equiv(env, ak, bk) && self.member_fits(env, a, b, true)
            }
            (Ty::Set(a), Ty::Set(b)) => self.equiv(env, a, b),
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .zip(b)
                        .all(|(a, b)| self.member_fits(env, a, b, false))
            }
            (Ty::Record(a, a_open), Ty::Record(b, b_open)) => {
                (*b_open || !a_open && a.len() == b.len())
                    && b.iter().all(|(name, b)| {
                        a.get(name)
                            .is_some_and(|a| self.member_fits(env, a, b, false))
                    })
            }
            (Ty::Callable(a), Ty::Callable(b)) => self.callable_fits(env, a, b, allow_via_coercion),
            (
                Ty::TypeFn {
                    params: ap,
                    result: ar,
                },
                Ty::TypeFn {
                    params: ep,
                    result: er,
                },
            ) => {
                ap.len() == ep.len()
                    && ap.iter().zip(ep).all(|(a, e)| self.fits_nested(env, e, a))
                    && self.fits_nested(env, ar, er)
            }
            (Ty::Adt(a), Ty::Adt(b)) if a.definition == b.definition => {
                a.arguments.len() == b.arguments.len()
                    && a.arguments.iter().zip(&b.arguments).enumerate().all(
                        |(idx, (actual, expected))| match (actual, expected) {
                            (GenericValue::Type(actual), GenericValue::Type(expected)) => {
                                if self.adt_param_is_covariant(env, a, idx) {
                                    self.fits_nested(env, actual, expected)
                                } else {
                                    self.equiv(env, actual, expected)
                                }
                            }
                            (GenericValue::Effects(actual), GenericValue::Effects(expected)) => {
                                if !expected.infers.is_empty() {
                                    for &eid in &expected.infers {
                                        if let Some(slot) = self.infer.effect_infers.get_mut(eid) {
                                            slot.merge(actual);
                                        }
                                    }
                                    true
                                } else {
                                    actual == expected
                                }
                            }
                            _ => actual == expected,
                        },
                    )
            }
            _ => false,
        }
    }

    fn adt_param_is_covariant(&mut self, env: &Env, adt: &Adt, param_idx: usize) -> bool {
        let mut active = HashSet::new();
        self.adt_param_is_covariant_inner(env, adt.definition, adt.kind, param_idx, &mut active)
    }

    fn adt_param_is_covariant_inner(
        &mut self,
        env: &Env,
        def_id: DefinitionId,
        kind: AdtKind,
        param_idx: usize,
        active: &mut HashSet<(DefinitionId, usize)>,
    ) -> bool {
        if !active.insert((def_id, param_idx)) {
            return true;
        }
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            active.remove(&(def_id, param_idx));
            if matches!(
                self.hir.std_type(def_id),
                Some(lang_hir::StdType::Option | lang_hir::StdType::Result)
            ) {
                return true;
            }
            return self
                .imported
                .type_meta
                .get(&def_id)
                .is_some_and(|meta| meta.covariant_params.contains(&param_idx));
        };
        let def_file = def.name.span.file;
        let Some(decl) = (match &self.ast(def_file).stmt(stmt).value.kind {
            StmtKind::Type(decl) => Some(decl.clone()),
            _ => None,
        }) else {
            active.remove(&(def_id, param_idx));
            return false;
        };
        let make_adt = |arguments: Vec<GenericValue>| Adt {
            definition: def_id,
            kind,
            rep_vis: decl.rep_vis,
            is_linear: decl.is_linear,
            defining_scope: def.scope,
            visibility: def.visibility,
            arguments,
        };
        let dummy = make_adt(Vec::new());
        let accessible = self.is_fully_accessible_in(&dummy, env.ctx.scope);
        let Some(param_id) = decl
            .generics
            .get(param_idx)
            .and_then(|p| self.resolve(p.name.span))
        else {
            active.remove(&(def_id, param_idx));
            return false;
        };
        let is_gadt_ast = matches!(
            &decl.definition,
            lang_syntax::syntax::TypeDefinition::Sum(variants)
                if variants
                    .iter()
                    .any(|v| matches!(v, lang_syntax::syntax::Variant::Constructor { result: Some(_), .. }))
        );
        if self.adts.dependent_adts.contains(&def_id)
            || self.adts.gadt_sums.contains(&def_id)
            || is_gadt_ast
        {
            active.remove(&(def_id, param_idx));
            return false;
        }
        let result = match kind {
            AdtKind::Nominal => {
                let layout = if let Some(layout) = self.adts.nominal_layouts.get(&def_id).cloned() {
                    Some(layout)
                } else if let lang_syntax::syntax::TypeDefinition::Data(ty_id) = decl.definition {
                    let mut local = Env::new(def_file, def.scope);
                    local.flags.shadow = true;
                    for gp in &decl.generics {
                        if let Some(pid) = self.resolve(gp.name.span) {
                            local
                                .generics_mut()
                                .values
                                .insert(pid, GenericValue::Type(Ty::Param(pid)));
                        }
                    }
                    Some(self.type_expr(&mut local, ty_id))
                } else {
                    None
                };
                if let Some(layout) = layout {
                    if !accessible {
                        // Sealed nominals are covariant in `param_idx` only when `param_id` occurs
                        // non-phantomly in the private representation, is not marked `Meta::Owns`,
                        // and appears strictly in covariant immutable positions.
                        let port = self.adt_portability_attrs(def_id);
                        self.ty_mentions_param(&layout, param_id)
                            && !port.owns_params.contains(&param_idx)
                            && self.ty_is_covariant_in(env, &layout, param_id, active)
                    } else {
                        self.ty_is_covariant_in(env, &layout, param_id, active)
                    }
                } else {
                    false
                }
            }
            AdtKind::Sum => {
                let variants = if let Some(variants) = self.adts.sum_variant_payloads.get(&def_id) {
                    variants.clone()
                } else {
                    let args = decl
                        .generics
                        .iter()
                        .filter_map(|p| self.resolve(p.name.span))
                        .map(|pid| GenericValue::Type(Ty::Param(pid)))
                        .collect();
                    let temp_adt = make_adt(args);
                    self.sum_variants(&temp_adt)
                };
                let modes_by_var = self.adts.sum_variant_member_modes.get(&def_id).cloned();
                let mut mentions = false;
                let mut all_cov = true;
                'sum_cov: for (tag, payload_tys) in &variants {
                    let var_modes = modes_by_var.as_ref().and_then(|m| m.get(tag));
                    for (p_idx, ty) in payload_tys.iter().enumerate() {
                        if self.ty_mentions_param(ty, param_id) {
                            mentions = true;
                            let is_mut = var_modes.and_then(|ms| ms.get(p_idx)).is_some_and(|m| {
                                m.variable
                                    || matches!(
                                        m.mode,
                                        lang_syntax::syntax::Mode::Mut
                                            | lang_syntax::syntax::Mode::Shared
                                    )
                            });
                            if is_mut || !self.ty_is_covariant_in(env, ty, param_id, active) {
                                all_cov = false;
                                break 'sum_cov;
                            }
                        }
                    }
                }
                if !accessible {
                    let port = self.adt_portability_attrs(def_id);
                    mentions && !port.owns_params.contains(&param_idx) && all_cov
                } else {
                    all_cov
                }
            }
        };
        active.remove(&(def_id, param_idx));
        result
    }

    fn ty_mentions_param(&self, ty: &Ty, param_id: DefinitionId) -> bool {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Param(id) => *id == param_id,
            Ty::Projection(base, _) | Ty::Refined(base, _) => {
                self.ty_mentions_param(base, param_id)
            }
            Ty::TypeValue(Some(inner)) => self.ty_mentions_param(inner, param_id),
            Ty::Array(m) => self.ty_mentions_param(&m.ty, param_id),
            Ty::Map(k, m) => {
                self.ty_mentions_param(k, param_id) || self.ty_mentions_param(&m.ty, param_id)
            }
            Ty::Set(e) => self.ty_mentions_param(e, param_id),
            Ty::Tuple(ms) => ms.iter().any(|m| self.ty_mentions_param(&m.ty, param_id)),
            Ty::Record(fs, _) => fs.values().any(|m| self.ty_mentions_param(&m.ty, param_id)),
            Ty::Domain(ms) | Ty::Fragment(_, ms) => {
                ms.iter().any(|m| self.ty_mentions_param(m, param_id))
            }
            Ty::Callable(sig) => {
                sig.parameters
                    .iter()
                    .any(|p| self.ty_mentions_param(&p.ty, param_id))
                    || self.ty_mentions_param(&sig.result, param_id)
            }
            Ty::TypeFn { params, result } => {
                params.iter().any(|p| self.ty_mentions_param(p, param_id))
                    || self.ty_mentions_param(result, param_id)
            }
            Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
                GenericValue::Type(t) => self.ty_mentions_param(t, param_id),
                _ => false,
            }),
            _ => false,
        }
    }

    fn ty_is_covariant_in(
        &mut self,
        env: &Env,
        ty: &Ty,
        param_id: DefinitionId,
        active: &mut HashSet<(DefinitionId, usize)>,
    ) -> bool {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Param(_) => true,
            Ty::Refined(inner, _) => self.ty_is_covariant_in(env, inner, param_id, active),
            Ty::Array(m) => {
                if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                    !self.ty_mentions_param(&m.ty, param_id)
                } else {
                    self.ty_is_covariant_in(env, &m.ty, param_id, active)
                }
            }
            Ty::Map(k, m) => {
                !self.ty_mentions_param(k, param_id)
                    && if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                        !self.ty_mentions_param(&m.ty, param_id)
                    } else {
                        self.ty_is_covariant_in(env, &m.ty, param_id, active)
                    }
            }
            Ty::Set(e) => !self.ty_mentions_param(e, param_id),
            Ty::Tuple(ms) => ms.iter().all(|m| {
                if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                    !self.ty_mentions_param(&m.ty, param_id)
                } else {
                    self.ty_is_covariant_in(env, &m.ty, param_id, active)
                }
            }),
            Ty::Record(fs, _) => fs.values().all(|m| {
                if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                    !self.ty_mentions_param(&m.ty, param_id)
                } else {
                    self.ty_is_covariant_in(env, &m.ty, param_id, active)
                }
            }),
            Ty::Callable(sig) => {
                !sig.parameters
                    .iter()
                    .any(|p| self.ty_mentions_param(&p.ty, param_id))
                    && self.ty_is_covariant_in(env, &sig.result, param_id, active)
            }
            Ty::TypeFn { params, result } => {
                !params.iter().any(|p| self.ty_mentions_param(p, param_id))
                    && self.ty_is_covariant_in(env, result, param_id, active)
            }
            Ty::Adt(adt) => adt
                .arguments
                .iter()
                .enumerate()
                .all(|(idx, arg)| match arg {
                    GenericValue::Type(t) if self.ty_mentions_param(t, param_id) => {
                        self.adt_param_is_covariant_inner(
                            env,
                            adt.definition,
                            adt.kind,
                            idx,
                            active,
                        ) && self.ty_is_covariant_in(env, t, param_id, active)
                    }
                    _ => true,
                }),
            Ty::Projection(base, _) => !self.ty_mentions_param(base, param_id),
            Ty::Unknown => false,
            _ => true,
        }
    }

    pub(crate) fn equiv(&mut self, env: &Env, a: &Ty, b: &Ty) -> bool {
        let a = self.normalize(a);
        let b = self.normalize(b);
        if a == b || matches!(a, Ty::Unknown) || matches!(b, Ty::Unknown) {
            return true;
        }
        match (&a, &b) {
            (Ty::Infer(var), _) if self.is_float_infer(*var) => {
                let Some(target) = self.resolve_float_infer_target(env, &b) else {
                    return false;
                };
                if let Ty::Infer(other) = target {
                    self.infer.float_infers.insert(other);
                }
                self.bind_variable(*var, &target)
            }
            (_, Ty::Infer(var)) if self.is_float_infer(*var) => {
                let Some(target) = self.resolve_float_infer_target(env, &a) else {
                    return false;
                };
                if let Ty::Infer(other) = target {
                    self.infer.float_infers.insert(other);
                }
                self.bind_variable(*var, &target)
            }
            (Ty::Infer(var), _) => self.bind_variable(*var, &b),
            (_, Ty::Infer(var)) => self.bind_variable(*var, &a),
            (Ty::Literal(x), Ty::Literal(y)) => x == y,
            (Ty::Refined(xb, xr), Ty::Refined(yb, yr)) => {
                self.equiv(env, xb, yb) && self.refinements_equiv(xr, yr)
            }
            (Ty::Literal(_), _) | (_, Ty::Literal(_)) => false,
            (Ty::Refined(..), _) | (_, Ty::Refined(..)) => false,
            (Ty::Param(id), _) => env
                .generics
                .values
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| found != &a && self.equiv(env, found, &b)),
            (_, Ty::Param(id)) => env
                .generics
                .values
                .get(id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty),
                    _ => None,
                })
                .is_some_and(|found| found != &b && self.equiv(env, &a, found)),
            (Ty::TypeValue(Some(x)), Ty::TypeValue(Some(y))) => self.equiv(env, x, y),
            (Ty::Fragment(left, x), Ty::Fragment(right, y)) if left == right => {
                x.len() == y.len() && x.iter().zip(y).all(|(a, b)| self.equiv(env, a, b))
            }
            (Ty::Domain(x), Ty::Domain(y)) => {
                x.len() == y.len() && x.iter().zip(y).all(|(a, b)| self.equiv(env, a, b))
            }
            (Ty::Array(x), Ty::Array(y)) => self.member_equiv(env, x, y),
            (Ty::Map(xk, x), Ty::Map(yk, y)) => {
                self.equiv(env, xk, yk) && self.member_equiv(env, x, y)
            }
            (Ty::Set(x), Ty::Set(y)) => self.equiv(env, x, y),
            (Ty::Tuple(x), Ty::Tuple(y)) => {
                x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.member_equiv(env, x, y))
            }
            (Ty::Record(x, x_open), Ty::Record(y, y_open)) => {
                x_open == y_open
                    && x.len() == y.len()
                    && x.iter()
                        .all(|(k, xv)| y.get(k).is_some_and(|yv| self.member_equiv(env, xv, yv)))
            }
            (Ty::Callable(x), Ty::Callable(y)) => self.callable_equiv(env, x, y),
            (
                Ty::TypeFn {
                    params: xp,
                    result: xr,
                },
                Ty::TypeFn {
                    params: yp,
                    result: yr,
                },
            ) => {
                xp.len() == yp.len()
                    && xp.iter().zip(yp).all(|(a, b)| self.equiv(env, a, b))
                    && self.equiv(env, xr, yr)
            }
            (Ty::Adt(x), Ty::Adt(y)) if x.definition == y.definition => {
                x.arguments.len() == y.arguments.len()
                    && x.arguments
                        .iter()
                        .zip(&y.arguments)
                        .all(|(xa, ya)| match (xa, ya) {
                            (GenericValue::Type(xt), GenericValue::Type(yt)) => {
                                self.equiv(env, xt, yt)
                            }
                            _ => xa == ya,
                        })
            }
            _ => false,
        }
    }

    fn refinements_equiv(
        &self,
        xr: &[crate::TypeRefinement],
        yr: &[crate::TypeRefinement],
    ) -> bool {
        if xr.len() != yr.len() {
            return false;
        }
        xr.iter().zip(yr).all(|(a, b)| self.refinement_equiv(a, b))
    }

    fn refinement_equiv(&self, a: &crate::TypeRefinement, b: &crate::TypeRefinement) -> bool {
        use crate::TypeRefinement;
        match (a, b) {
            (
                TypeRefinement::IntRange {
                    lo: xlo,
                    hi: xhi,
                    inclusive: xinc,
                },
                TypeRefinement::IntRange {
                    lo: ylo,
                    hi: yhi,
                    inclusive: yinc,
                },
            )
            | (
                TypeRefinement::ArrayLen {
                    lo: xlo,
                    hi: xhi,
                    inclusive: xinc,
                },
                TypeRefinement::ArrayLen {
                    lo: ylo,
                    hi: yhi,
                    inclusive: yinc,
                },
            ) => xlo == ylo && xhi == yhi && xinc == yinc,
            (
                TypeRefinement::FloatRange {
                    lo: xlo,
                    hi: xhi,
                    inclusive: xinc,
                },
                TypeRefinement::FloatRange {
                    lo: ylo,
                    hi: yhi,
                    inclusive: yinc,
                },
            ) => xlo == ylo && xhi == yhi && xinc == yinc,
            (TypeRefinement::ValueUnion(xs), TypeRefinement::ValueUnion(ys)) => xs == ys,
            (TypeRefinement::SingletonExpr(x), TypeRefinement::SingletonExpr(y)) => x == y,
            (
                TypeRefinement::BoolSingleton { file: xf, pred: xp },
                TypeRefinement::BoolSingleton { file: yf, pred: yp },
            ) => match (xp, yp) {
                (
                    crate::BoolSingletonPred::Has {
                        container: xc,
                        key: xk,
                    },
                    crate::BoolSingletonPred::Has {
                        container: yc,
                        key: yk,
                    },
                ) => xc == yc && self.ast_exprs_equiv(*xf, *xk, *yf, *yk),
                (
                    crate::BoolSingletonPred::Named {
                        tf_id: xid,
                        value_args: xargs,
                    },
                    crate::BoolSingletonPred::Named {
                        tf_id: yid,
                        value_args: yargs,
                    },
                ) => xid == yid && self.proof_ast_args_equiv(*xf, xargs, *yf, yargs),
                (crate::BoolSingletonPred::Expr(xe), crate::BoolSingletonPred::Expr(ye)) => {
                    self.ast_exprs_equiv(*xf, *xe, *yf, *ye)
                }
                _ => false,
            },
            (
                TypeRefinement::NamedGuard {
                    tf_id: xid,
                    file: xf,
                    value_args: xargs,
                    ..
                },
                TypeRefinement::NamedGuard {
                    tf_id: yid,
                    file: yf,
                    value_args: yargs,
                    ..
                },
            ) => xid == yid && self.proof_ast_args_equiv(*xf, xargs, *yf, yargs),
            (
                TypeRefinement::ExprGuard {
                    file: xf, expr: xe, ..
                },
                TypeRefinement::ExprGuard {
                    file: yf, expr: ye, ..
                },
            ) => self.ast_exprs_equiv(*xf, *xe, *yf, *ye),
            (TypeRefinement::Pred(xp), TypeRefinement::Pred(yp)) => xp == yp,
            _ => false,
        }
    }

    fn proof_ast_args_equiv(
        &self,
        xf: lang_source::span::FileId,
        xargs: &[Option<crate::ProofAstArg>],
        yf: lang_source::span::FileId,
        yargs: &[Option<crate::ProofAstArg>],
    ) -> bool {
        if xargs.len() != yargs.len() {
            return false;
        }
        xargs.iter().zip(yargs).all(|(xa, ya)| match (xa, ya) {
            (None, None) => true,
            (Some(crate::ProofAstArg::Int(x)), Some(crate::ProofAstArg::Int(y))) => x == y,
            (Some(crate::ProofAstArg::ConstDef(xi)), Some(crate::ProofAstArg::ConstDef(yi))) => {
                xi == yi
            }
            (Some(crate::ProofAstArg::TypeFnRef(xi)), Some(crate::ProofAstArg::TypeFnRef(yi))) => {
                xi == yi
            }
            (Some(crate::ProofAstArg::Type(xf2, xt)), Some(crate::ProofAstArg::Type(yf2, yt))) => {
                if xf2 == yf2 && xt == yt {
                    true
                } else {
                    match (&self.ast(*xf2).ty(*xt).value, &self.ast(*yf2).ty(*yt).value) {
                        (
                            lang_syntax::syntax::Type::Named(xp),
                            lang_syntax::syntax::Type::Named(yp),
                        ) => {
                            self.resolve(xp.span) == self.resolve(yp.span)
                                && self.resolve(xp.span).is_some()
                        }
                        _ => false,
                    }
                }
            }
            (Some(crate::ProofAstArg::Len(xe)), Some(crate::ProofAstArg::Len(ye)))
            | (Some(crate::ProofAstArg::Expr(xe)), Some(crate::ProofAstArg::Expr(ye))) => {
                self.ast_exprs_equiv(xf, *xe, yf, *ye)
            }
            (
                Some(crate::ProofAstArg::Range {
                    lo: xl,
                    hi: xh,
                    inclusive: xi,
                }),
                Some(crate::ProofAstArg::Range {
                    lo: yl,
                    hi: yh,
                    inclusive: yi,
                }),
            ) => {
                xi == yi
                    && match (xl, yl) {
                        (Some(a), Some(b)) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        (None, None) => true,
                        _ => false,
                    }
                    && match (xh, yh) {
                        (Some(a), Some(b)) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        (None, None) => true,
                        _ => false,
                    }
            }
            _ => false,
        })
    }

    fn ast_exprs_equiv(
        &self,
        xf: lang_source::span::FileId,
        xe: lang_syntax::syntax::ExprId,
        yf: lang_source::span::FileId,
        ye: lang_syntax::syntax::ExprId,
    ) -> bool {
        use lang_syntax::syntax::Expr;
        if xf == yf && xe == ye {
            return true;
        }
        let xnode = self.ast(xf).expr(xe);
        let ynode = self.ast(yf).expr(ye);
        match (&xnode.value, &ynode.value) {
            (Expr::Literal(xl), Expr::Literal(yl)) => {
                crate::literal(xl).ok() == crate::literal(yl).ok()
            }
            (Expr::Unit, Expr::Unit) => true,
            (Expr::Path(xp), Expr::Path(yp)) => {
                self.resolve(xp.span) == self.resolve(yp.span) && self.resolve(xp.span).is_some()
            }
            (Expr::Unary { op: xo, value: xv }, Expr::Unary { op: yo, value: yv }) => {
                xo.value == yo.value && self.ast_exprs_equiv(xf, *xv, yf, *yv)
            }
            (
                Expr::Binary {
                    op: xo,
                    left: xl,
                    right: xr,
                },
                Expr::Binary {
                    op: yo,
                    left: yl,
                    right: yr,
                },
            ) => {
                xo.value == yo.value
                    && self.ast_exprs_equiv(xf, *xl, yf, *yl)
                    && self.ast_exprs_equiv(xf, *xr, yf, *yr)
            }
            (
                Expr::Range {
                    start: xs,
                    end: xe2,
                    inclusive: xi,
                },
                Expr::Range {
                    start: ys,
                    end: ye2,
                    inclusive: yi,
                },
            ) => {
                xi == yi
                    && match (xs, ys) {
                        (Some(a), Some(b)) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        (None, None) => true,
                        _ => false,
                    }
                    && match (xe2, ye2) {
                        (Some(a), Some(b)) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        (None, None) => true,
                        _ => false,
                    }
            }
            (
                Expr::Call {
                    callee: xc,
                    args: xa,
                },
                Expr::Call {
                    callee: yc,
                    args: ya,
                },
            ) => {
                xa.len() == ya.len()
                    && self.ast_exprs_equiv(xf, *xc, yf, *yc)
                    && xa.iter().zip(ya).all(|(a, b)| {
                        a.mode == b.mode && self.ast_exprs_equiv(xf, a.value, yf, b.value)
                    })
            }
            (Expr::Raw { base: xb, safe: xs }, Expr::Raw { base: yb, safe: ys }) => {
                xs == ys && self.ast_exprs_equiv(xf, *xb, yf, *yb)
            }
            (
                Expr::Member {
                    base: xb,
                    member: xm,
                    safe: xs,
                },
                Expr::Member {
                    base: yb,
                    member: ym,
                    safe: ys,
                },
            ) => {
                xs == ys
                    && self.ast_exprs_equiv(xf, *xb, yf, *yb)
                    && match (xm, ym) {
                        (
                            lang_syntax::syntax::Member::Name(a),
                            lang_syntax::syntax::Member::Name(b),
                        )
                        | (
                            lang_syntax::syntax::Member::Index(a),
                            lang_syntax::syntax::Member::Index(b),
                        ) => a.value == b.value,
                        (
                            lang_syntax::syntax::Member::Computed(a),
                            lang_syntax::syntax::Member::Computed(b),
                        ) => self.ast_exprs_equiv(xf, *a, yf, *b),
                        _ => false,
                    }
            }
            _ => false,
        }
    }

    fn member_equiv(&mut self, env: &Env, a: &Member, b: &Member) -> bool {
        a.mode.variable == b.mode.variable
            && (a.mode.mode == b.mode.mode || a.mode.mode == Mode::Via || b.mode.mode == Mode::Via)
            && self.equiv(env, &a.ty, &b.ty)
    }

    fn callable_preconditions_fit(&mut self, actual: &Callable, expected: &Callable) -> bool {
        let required = &actual.preconditions;
        if required.is_empty()
            || crate::proofs::export_proofs_entail(&expected.preconditions, required)
        {
            return true;
        }

        // A generic fn(T) has no exported bounds for T at definition time.
        // Once T is inferred, the caller also guarantees its instantiated
        // parameter refinements. Only use predicates on the matching position.
        let mut facts = Vec::new();
        let locals = std::collections::HashMap::new();
        for (param_idx, param) in expected.parameters.iter().enumerate() {
            let subject = crate::solver::ProofPlace {
                param_idx,
                path: Vec::new(),
                is_entry: false,
            };
            self.export_ty_refinements(&param.ty, &subject, &locals, false, &mut facts);
        }
        facts.retain(|proof| proof.pred.is_some() && !proof.is_payload);
        if facts.is_empty() {
            return false;
        }
        facts.extend_from_slice(&expected.preconditions);
        crate::proofs::export_proofs_entail(&facts, required)
    }

    fn callable_equiv(&mut self, env: &Env, a: &Callable, b: &Callable) -> bool {
        let effects_eq = if !b.effect_infers.is_empty() && a.effect_infers.is_empty() {
            for &eid in &b.effect_infers {
                if let Some(slot) = self.infer.effect_infers.get_mut(eid) {
                    slot.merge(&crate::EffectRow {
                        concrete: a.effects.clone(),
                        vars: a.effect_vars.clone(),
                        infers: Vec::new(),
                        open: a.open_effects,
                    });
                }
            }
            true
        } else if !a.effect_infers.is_empty() && b.effect_infers.is_empty() {
            for &eid in &a.effect_infers {
                if let Some(slot) = self.infer.effect_infers.get_mut(eid) {
                    slot.merge(&crate::EffectRow {
                        concrete: b.effects.clone(),
                        vars: b.effect_vars.clone(),
                        infers: Vec::new(),
                        open: b.open_effects,
                    });
                }
            }
            true
        } else {
            let mut a_forbid = a.forbid_behaviors.clone();
            a_forbid.sort();
            a_forbid.dedup();
            let mut b_forbid = b.forbid_behaviors.clone();
            b_forbid.sort();
            b_forbid.dedup();
            let mut a_forbid_eff = a.forbid_effects.clone();
            a_forbid_eff.sort();
            a_forbid_eff.dedup();
            let mut b_forbid_eff = b.forbid_effects.clone();
            b_forbid_eff.sort();
            b_forbid_eff.dedup();
            a.open_effects == b.open_effects
                && a.effects == b.effects
                && a.effect_vars == b.effect_vars
                && a.forbid_all_effects == b.forbid_all_effects
                && a_forbid == b_forbid
                && a_forbid_eff == b_forbid_eff
        };
        let param_modes: Vec<Mode> = a
            .parameters
            .iter()
            .map(|p| self.parameter_callable_mode(env, p))
            .collect();
        let proofs_equiv = self.callable_preconditions_fit(a, b)
            && self.callable_preconditions_fit(b, a)
            && (a.postconditions.is_empty() && b.postconditions.is_empty()
                || (crate::proofs::export_proofs_entail_post(
                    &b.preconditions,
                    &param_modes,
                    &a.postconditions,
                    &b.postconditions,
                ) && crate::proofs::export_proofs_entail_post(
                    &a.preconditions,
                    &param_modes,
                    &b.postconditions,
                    &a.postconditions,
                )));
        a.is_linear == b.is_linear
            && a.parameters.len() == b.parameters.len()
            && effects_eq
            && a.open_state == b.open_state
            && a.state == b.state
            && (a.result_mode == b.result_mode
                || a.result_mode == Mode::Via
                || b.result_mode == Mode::Via)
            && a.parameters.iter().zip(&b.parameters).all(|(p, q)| {
                self.parameter_callable_mode(env, p) == self.parameter_callable_mode(env, q)
                    && self.equiv(env, &p.ty, &q.ty)
            })
            && self.equiv(env, &a.result, &b.result)
            && proofs_equiv
    }

    fn member_fits(&mut self, env: &Env, a: &Member, b: &Member, container: bool) -> bool {
        let mode_ok = a.mode.variable == b.mode.variable
            && (a.mode.mode == b.mode.mode || b.mode.mode == Mode::Via);
        if !mode_ok {
            return false;
        }
        if a.mode.variable || matches!(a.mode.mode, Mode::Mut | Mode::Shared) {
            return self.equiv(env, &a.ty, &b.ty);
        }
        if container {
            if self.equiv(env, &a.ty, &b.ty) {
                return true;
            }
            // Allow immutable container element refinement covariance (`[](0..n) <: []int`, `[]Byte <: []int`)
            // when element mode is non-writable (mutable outer containers enforce recursive invariance via
            // `violates_mutable_refinement_invariance`).
            let a_norm = self.normalize(&a.ty);
            let b_norm = self.normalize(&b.ty);
            return Self::ty_contains_refinement(&a_norm)
                && self.equiv(env, &a_norm.erased_base(), &b_norm.erased_base())
                && self.fits_nested(env, &a_norm, &b_norm);
        }
        self.fits_nested(env, &a.ty, &b.ty)
    }

    pub(crate) fn state_clause_fits(
        expected: &[crate::StateClause],
        clause: &crate::StateClause,
    ) -> bool {
        clause.fits(expected)
    }

    pub(crate) fn callable_state_fits(actual: &Callable, expected: &Callable) -> bool {
        if expected.is_detach() && !(actual.is_no_up() || actual.is_detach()) {
            return false;
        }
        if actual.has_env() && !(expected.has_env() || expected.open_state) {
            return false;
        }
        actual.capture_level() <= expected.capture_level()
    }

    fn member_via_all_plain(&self, actual_ty: &Ty, expected_ty: &Ty) -> bool {
        let a = self.normalize(actual_ty);
        let b = self.normalize(expected_ty);
        match (&a, &b) {
            (Ty::Refined(base, _), _) => self.member_via_all_plain(base, &b),
            (_, Ty::Refined(base, _)) => self.member_via_all_plain(&a, base),
            (Ty::Array(am), Ty::Array(bm)) | (Ty::Map(_, am), Ty::Map(_, bm)) => {
                (am.mode.mode != Mode::Via || bm.mode.mode == Mode::Plain)
                    && self.member_via_all_plain(&am.ty, &bm.ty)
            }
            (Ty::Tuple(at), Ty::Tuple(bt)) => {
                at.len() == bt.len()
                    && at.iter().zip(bt).all(|(am, bm)| {
                        (am.mode.mode != Mode::Via || bm.mode.mode == Mode::Plain)
                            && self.member_via_all_plain(&am.ty, &bm.ty)
                    })
            }
            (Ty::Record(af, _), Ty::Record(bf, _)) => af.iter().all(|(k, am)| {
                bf.get(k).is_some_and(|bm| {
                    (am.mode.mode != Mode::Via || bm.mode.mode == Mode::Plain)
                        && self.member_via_all_plain(&am.ty, &bm.ty)
                })
            }),
            (Ty::Adt(aa), Ty::Adt(ba)) if aa.definition == ba.definition => {
                aa.arguments.len() == ba.arguments.len()
                    && aa
                        .arguments
                        .iter()
                        .zip(&ba.arguments)
                        .all(|(x, y)| match (x, y) {
                            (crate::GenericValue::Type(tx), crate::GenericValue::Type(ty)) => {
                                self.member_via_all_plain(tx, ty)
                            }
                            _ => true,
                        })
            }
            _ => !a.has_via_members(),
        }
    }

    fn via_inputs_all_plain(&mut self, env: &Env, actual: &Callable, expected: &Callable) -> bool {
        actual
            .parameters
            .iter()
            .zip(&expected.parameters)
            .all(|(a, b)| {
                let am = self.parameter_callable_mode(env, a);
                let bm = self.parameter_callable_mode(env, b);
                if am == Mode::Via && bm != Mode::Plain {
                    return false;
                }
                if a.ty.has_via_members() && !self.member_via_all_plain(&a.ty, &b.ty) {
                    return false;
                }
                if a.ty.any_nested_callable(&|c| c.result_mode == Mode::Via) {
                    return match (a.ty.base_ty(), b.ty.base_ty()) {
                        (Ty::Callable(ac), Ty::Callable(bc)) if ac.result_mode == Mode::Via => {
                            bc.result_mode == Mode::Plain
                        }
                        _ => false,
                    };
                }
                true
            })
    }

    fn ref_inputs_all_immutable(
        &mut self,
        env: &Env,
        actual: &Callable,
        expected: &Callable,
    ) -> bool {
        if actual.is_with || actual.has_live_up() {
            return false;
        }
        self.via_inputs_all_plain(env, actual, expected)
            && actual
                .parameters
                .iter()
                .zip(&expected.parameters)
                .all(|(a, b)| {
                    let am = self.parameter_callable_mode(env, a);
                    let bm = self.parameter_callable_mode(env, b);
                    if am == Mode::Plain && !a.ty.has_via_members() {
                        true
                    } else {
                        bm == Mode::Plain
                            && self.carries_inherent_live_authority_ty(env, &b.ty) == Some(false)
                    }
                })
    }

    fn callable_fits(
        &mut self,
        env: &Env,
        actual: &Callable,
        expected: &Callable,
        allow_via_coercion: bool,
    ) -> bool {
        if actual.parameters.len() != expected.parameters.len() {
            return false;
        }
        if actual.is_linear && !expected.is_linear {
            return false;
        }
        if !Self::callable_state_fits(actual, expected) {
            return false;
        }
        if !(actual.result_mode == expected.result_mode
            || expected.result_mode == Mode::Via
            || actual.result_mode == Mode::New && expected.result_mode == Mode::Plain
            || (allow_via_coercion
                && actual.result_mode == Mode::Via
                && expected.result_mode == Mode::Plain
                && self.via_inputs_all_plain(env, actual, expected))
            || (actual.result_mode == Mode::Ref
                && expected.result_mode == Mode::Plain
                && self.ref_inputs_all_immutable(env, actual, expected)))
        {
            return false;
        }
        let mut alpha_map: std::collections::HashMap<DefinitionId, DefinitionId> =
            std::collections::HashMap::new();
        for (a_param, b_param) in actual.parameters.iter().zip(&expected.parameters) {
            Self::collect_erased_index_alpha_pairs(&a_param.ty, &b_param.ty, &mut alpha_map);
        }
        let rename_ty = |ty: &Ty| -> Ty {
            if alpha_map.is_empty() {
                ty.clone()
            } else {
                Self::alpha_rename_erased_indices_ty(ty, &alpha_map)
            }
        };
        // Check parameters BEFORE outer effects so contravariant parameter checks resolve
        // any `effect_infers` shared between callback parameters and `actual`'s outer row
        // (e.g. first-class functions desugared from implicit `@..`).
        let params_ok = actual
            .parameters
            .iter()
            .zip(&expected.parameters)
            .all(|(a, b)| {
                let am = self.parameter_callable_mode(env, a);
                let bm = self.parameter_callable_mode(env, b);
                let mode_ok = Self::callable_param_mode_fits(env, am, bm, allow_via_coercion);
                let is_writable_mode = matches!(am, Mode::Mut | Mode::Shared)
                    || (am == Mode::Via && !matches!(bm, Mode::Plain | Mode::Ref));
                let a_ty = rename_ty(&a.ty);
                mode_ok
                    && self.fits_nested(env, &b.ty, &a_ty)
                    && (!is_writable_mode
                        || !self.violates_mutable_refinement_invariance(
                            env,
                            &b.ty,
                            &a_ty,
                            lang_syntax::syntax::Mode::Shared,
                        ))
            });
        if !params_ok {
            return false;
        }
        let actual_row = self.normalize_effect_row(&crate::EffectRow {
            concrete: actual.effects.clone(),
            vars: actual.effect_vars.clone(),
            infers: actual.effect_infers.clone(),
            open: actual.open_effects,
        });
        let forbid_ctl_ok = !expected.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
            || actual.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
            || (!actual_row.open
                && actual_row.concrete.iter().all(|eff| {
                    expected
                        .effects
                        .iter()
                        .any(|cover| self.effect_covers(cover, eff))
                        || !self.effect_label_has_ctl(eff)
                })
                && actual_row
                    .vars
                    .iter()
                    .all(|v| expected.effect_vars.contains(v)));
        let forbid_effects_ok = if expected.forbid_all_effects {
            !actual_row.open && actual_row.concrete.is_empty() && actual_row.vars.is_empty()
        } else {
            expected.forbid_effects.iter().all(|forbid_eff| {
                let actual_forbids_it = actual.forbid_all_effects
                    || actual.forbid_effects.iter().any(|af| {
                        self.effect_covers(af, forbid_eff) || self.effect_covers(forbid_eff, af)
                    });
                let open_ok = !actual_row.open || actual_forbids_it;
                let concrete_ok = actual_row.concrete.iter().all(|eff| {
                    !self.effect_covers(forbid_eff, eff) && !self.effect_covers(eff, forbid_eff)
                });
                let vars_ok = actual_row.vars.is_empty() || actual_forbids_it;
                open_ok && concrete_ok && vars_ok
            })
        };
        if !forbid_ctl_ok || !forbid_effects_ok {
            return false;
        }
        let effects_ok = if !expected.effect_infers.is_empty() {
            // Union any effects of `actual` not already covered by `expected`'s explicit effects/vars
            // into each effect inference variable on `expected`.
            let mut extra_concrete: Vec<String> = actual_row
                .concrete
                .iter()
                .filter(|eff| {
                    !expected
                        .effects
                        .iter()
                        .any(|cover| self.effect_covers(cover, eff))
                })
                .cloned()
                .collect();
            extra_concrete.sort();
            extra_concrete.dedup();
            let extra_vars: Vec<DefinitionId> = actual_row
                .vars
                .iter()
                .filter(|v| !expected.effect_vars.contains(v))
                .copied()
                .collect();
            let extra_infers: Vec<usize> = actual
                .effect_infers
                .iter()
                .filter(|i| !expected.effect_infers.contains(i))
                .copied()
                .collect();
            for &eid in &expected.effect_infers {
                if let Some(slot) = self.infer.effect_infers.get_mut(eid) {
                    slot.merge(&crate::EffectRow {
                        concrete: extra_concrete.clone(),
                        vars: extra_vars.clone(),
                        infers: extra_infers.clone(),
                        open: actual_row.open,
                    });
                }
            }
            true
        } else if expected.open_effects {
            true
        } else {
            !actual_row.open
                && actual_row.concrete.iter().all(|effect| {
                    expected
                        .effects
                        .iter()
                        .any(|cover| self.effect_covers(cover, effect))
                })
                && actual_row
                    .vars
                    .iter()
                    .all(|v| expected.effect_vars.contains(v))
        };
        let param_modes: Vec<Mode> = expected
            .parameters
            .iter()
            .map(|p| self.parameter_callable_mode(env, p))
            .collect();
        let pre_ok = self.callable_preconditions_fit(actual, expected);
        let post_ok = expected.postconditions.is_empty()
            || crate::proofs::export_proofs_entail_post(
                &expected.preconditions,
                &param_modes,
                &actual.postconditions,
                &expected.postconditions,
            );
        let actual_result = rename_ty(&actual.result);
        effects_ok && self.fits_nested(env, &actual_result, &expected.result) && pre_ok && post_ok
    }

    fn collect_erased_index_alpha_pairs(
        actual: &Ty,
        expected: &Ty,
        out: &mut std::collections::HashMap<DefinitionId, DefinitionId>,
    ) {
        if let (Ty::Refined(a_base, a_refs), Ty::Refined(e_base, e_refs)) = (actual, expected) {
            for (ar, er) in a_refs.iter().zip(e_refs) {
                if let (
                    crate::TypeRefinement::ArrayLen {
                        lo: Some(crate::BoundExpr::Place(ap1, 0)),
                        hi: Some(crate::BoundExpr::Place(ap2, 0)),
                        inclusive: true,
                    },
                    crate::TypeRefinement::ArrayLen {
                        lo: Some(crate::BoundExpr::Place(ep1, 0)),
                        hi: Some(crate::BoundExpr::Place(ep2, 0)),
                        inclusive: true,
                    },
                ) = (ar, er)
                    && ap1 == ap2
                    && ep1 == ep2
                    && ap1.path.is_empty()
                    && ep1.path.is_empty()
                    && ap1.root != ep1.root
                {
                    out.entry(ap1.root).or_insert(ep1.root);
                }
            }
            Self::collect_erased_index_alpha_pairs(a_base, e_base, out);
        }
    }

    fn alpha_rename_bound(
        b: &crate::BoundExpr,
        map: &std::collections::HashMap<DefinitionId, DefinitionId>,
    ) -> crate::BoundExpr {
        match b {
            crate::BoundExpr::Place(p, off) => {
                let mut np = p.clone();
                if let Some(&target) = map.get(&np.root) {
                    np.root = target;
                }
                crate::BoundExpr::Place(np, *off)
            }
            crate::BoundExpr::Len(p, off) => {
                let mut np = p.clone();
                if let Some(&target) = map.get(&np.root) {
                    np.root = target;
                }
                crate::BoundExpr::Len(np, *off)
            }
            other => other.clone(),
        }
    }

    fn alpha_rename_erased_indices_ty(
        ty: &Ty,
        map: &std::collections::HashMap<DefinitionId, DefinitionId>,
    ) -> Ty {
        match ty {
            Ty::Refined(base, refs) => Ty::Refined(
                Box::new(Self::alpha_rename_erased_indices_ty(base, map)),
                refs.iter()
                    .map(|r| match r {
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            crate::TypeRefinement::ArrayLen {
                                lo: lo.as_ref().map(|b| Self::alpha_rename_bound(b, map)),
                                hi: hi.as_ref().map(|b| Self::alpha_rename_bound(b, map)),
                                inclusive: *inclusive,
                            }
                        }
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            crate::TypeRefinement::IntRange {
                                lo: lo.as_ref().map(|b| Self::alpha_rename_bound(b, map)),
                                hi: hi.as_ref().map(|b| Self::alpha_rename_bound(b, map)),
                                inclusive: *inclusive,
                            }
                        }
                        crate::TypeRefinement::SingletonExpr(b) => {
                            crate::TypeRefinement::SingletonExpr(Self::alpha_rename_bound(b, map))
                        }
                        crate::TypeRefinement::Pred(pred) => {
                            let mapped = pred
                                .map_atoms(&mut |a| {
                                    Some(match a {
                                        crate::RefinementAtom::Bound(b) => {
                                            crate::RefinementAtom::Bound(Self::alpha_rename_bound(
                                                b, map,
                                            ))
                                        }
                                        other => other.clone(),
                                    })
                                })
                                .unwrap_or_else(|| pred.clone());
                            crate::TypeRefinement::Pred(mapped)
                        }
                        other => other.clone(),
                    })
                    .collect(),
            ),
            Ty::Array(m) => Ty::Array(Box::new(crate::Member {
                mode: m.mode,
                ty: Self::alpha_rename_erased_indices_ty(&m.ty, map),
            })),
            Ty::Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|m| crate::Member {
                        mode: m.mode,
                        ty: Self::alpha_rename_erased_indices_ty(&m.ty, map),
                    })
                    .collect(),
            ),
            Ty::Record(fields, open) => Ty::Record(
                fields
                    .iter()
                    .map(|(k, m)| {
                        (
                            k.clone(),
                            crate::Member {
                                mode: m.mode,
                                ty: Self::alpha_rename_erased_indices_ty(&m.ty, map),
                            },
                        )
                    })
                    .collect(),
                *open,
            ),
            other => other.clone(),
        }
    }

    fn callable_param_mode_fits(env: &Env, am: Mode, bm: Mode, allow_via_coercion: bool) -> bool {
        am == bm
            || (am == Mode::Ref && bm == Mode::Plain)
            || (env.flags.allow_concrete_via_callback
                && bm == Mode::Via
                && matches!(
                    am,
                    Mode::Plain | Mode::Ref | Mode::Mut | Mode::Shared | Mode::New
                ))
            || (allow_via_coercion && am == Mode::Via && matches!(bm, Mode::Plain | Mode::Ref))
    }

    pub(crate) fn require(&mut self, env: &Env, span: Span, actual: &Ty, expected: &Ty) -> bool {
        if env.frame.staging_owner.is_some()
            && !env.flags.require_concrete_types
            && env.ctx.phase == Phase::Runtime
            && actual != expected
            && (actual.has_computed_type() || expected.has_computed_type())
        {
            let erase_pending = |ty: &Ty| {
                crate::check::transform(ty, &mut |candidate| {
                    matches!(candidate, Ty::Computed(_)).then_some(Ty::Unknown)
                })
            };
            if self.fits(env, &erase_pending(actual), &erase_pending(expected)) {
                self.stage_type_check(
                    env,
                    span,
                    crate::staging::StaticObligation::Assignable {
                        actual: self.normalize(actual),
                        expected: self.normalize(expected),
                    },
                );
                return true;
            }
        }
        if self.fits(env, actual, expected) {
            if !env.flags.shadow {
                let norm_actual = self.normalize(actual);
                let norm_expected = self.normalize(expected);
                if let (Ty::Callable(a), Ty::Callable(e)) = (&norm_actual, &norm_expected)
                    && a.parameters.len() == e.parameters.len()
                    && a.parameters.iter().zip(&e.parameters).any(|(ap, ep)| {
                        (self.parameter_callable_mode(env, ap) == Mode::Via
                            && matches!(
                                self.parameter_callable_mode(env, ep),
                                Mode::Plain | Mode::Ref
                            ))
                            || (ap.ty.has_via_members() && !ep.ty.has_via_members())
                    })
                {
                    let expected_modes = a
                        .parameters
                        .iter()
                        .zip(&e.parameters)
                        .map(|(ap, ep)| {
                            if ap.ty.has_via_members()
                                && !ep.ty.has_via_members()
                                && self.member_via_all_plain(&ap.ty, &ep.ty)
                            {
                                Mode::Plain
                            } else {
                                self.parameter_callable_mode(env, ep)
                            }
                        })
                        .collect();
                    self.via_callable_coercions.insert(span, expected_modes);
                }
            }
            return true;
        }
        if let Some((code, cause_span)) = self.proof_scratch.narrow_errors.get(&span).copied() {
            self.error_diag(
                Diagnostic::error(code, span, "previous narrowing no longer holds")
                    .with_label(cause_span, "narrowing invalidated here"),
            );
            return false;
        }
        let actual = self.normalize(actual);
        let expected = self.normalize(expected);
        let (expected_text, actual_text) = mismatch_types(self.hir, &expected, &actual);
        if let (Ty::Callable(actual_call), Ty::Callable(expected_call)) = (&actual, &expected) {
            let mut diag = self.diagnose_callable_mismatch(env, span, actual_call, expected_call);
            diag = diag.with_note(format!(
                "expected `{expected_text}`\n   found `{actual_text}`"
            ));
            self.diagnostics.push(diag);
            return false;
        }
        if let (Some(actual_call), Some(expected_call)) = (
            self.extract_ctl_callable(&actual),
            self.extract_ctl_callable(&expected),
        ) {
            let mut diag = self.diagnose_callable_mismatch(env, span, &actual_call, &expected_call);
            diag = diag.with_note(format!(
                "expected `{expected_text}`\n   found `{actual_text}`"
            ));
            self.diagnostics.push(diag);
            return false;
        }
        self.error(
            Code::E0301,
            span,
            format!("expected {expected_text}, found {actual_text}"),
        );
        false
    }

    fn diagnose_callable_mismatch(
        &mut self,
        env: &Env,
        span: Span,
        actual: &Callable,
        expected: &Callable,
    ) -> lang_source::diag::Diagnostic {
        use lang_source::diag::Diagnostic;

        // Preserve diagnostic code precedence: E0314 > E0407 > E0616 > E0534.
        if actual.parameters.len() != expected.parameters.len() {
            return Diagnostic::error(
                Code::E0314,
                span,
                format!(
                    "callable parameter count mismatch: expected {}, found {}",
                    expected.parameters.len(),
                    actual.parameters.len()
                ),
            );
        }
        for (idx, (a, b)) in actual
            .parameters
            .iter()
            .zip(&expected.parameters)
            .enumerate()
        {
            let am = self.parameter_callable_mode(env, a);
            let bm = self.parameter_callable_mode(env, b);
            if !Self::callable_param_mode_fits(env, am, bm, true) {
                let mode_str = |m: Mode| match m {
                    Mode::Plain => "plain",
                    Mode::Ref => "ref",
                    Mode::Mut => "mut",
                    Mode::Shared => "^mut",
                    Mode::New => "new",
                    Mode::Via => "via",
                };
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    format!(
                        "callable parameter {} mode mismatch: expected '{}' mode, found '{}'",
                        idx + 1,
                        mode_str(bm),
                        mode_str(am),
                    ),
                );
            }
        }
        if actual.is_linear && !expected.is_linear {
            return Diagnostic::error(
                Code::E0625,
                span,
                "one-shot 'linear fn' cannot satisfy reusable 'fn' type",
            );
        }
        let actual_row = self.normalize_effect_row(&crate::EffectRow {
            concrete: actual.effects.clone(),
            vars: actual.effect_vars.clone(),
            infers: actual.effect_infers.clone(),
            open: actual.open_effects,
        });
        if expected.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
            && !actual.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
        {
            let ctl_effs: Vec<String> = actual_row
                .concrete
                .iter()
                .filter(|eff| {
                    !expected
                        .effects
                        .iter()
                        .any(|cover| self.effect_covers(cover, eff))
                        && self.effect_label_has_ctl(eff)
                })
                .cloned()
                .collect();
            let ctl_vars: Vec<String> = actual_row
                .vars
                .iter()
                .filter(|v| !expected.effect_vars.contains(v))
                .map(|v| format!("@{}", self.hir.definition(*v).name.value))
                .collect();
            if actual_row.open || !ctl_effs.is_empty() || !ctl_vars.is_empty() {
                let mut diag = Diagnostic::error(
                    Code::E0616,
                    span,
                    "callable using ctl effect cannot be passed to a '@no(ctl)' target",
                );
                if !ctl_effs.is_empty() || !ctl_vars.is_empty() {
                    let mut items: Vec<String> =
                        ctl_effs.into_iter().map(|e| format!("@{e}")).collect();
                    items.extend(ctl_vars);
                    diag = diag.with_help(format!(
                        "handle {} locally or widen the target to allow ctl effects",
                        items.join(", ")
                    ));
                } else {
                    diag = diag.with_help(
                        "widen the target to '@..' or restrict the callback with '@no(ctl)'",
                    );
                }
                return diag;
            }
        }
        if !expected.open_effects && expected.effect_infers.is_empty() {
            let mut missing: Vec<String> = actual_row
                .concrete
                .iter()
                .filter(|e| !expected.effects.iter().any(|c| self.effect_covers(c, e)))
                .map(|e| format!("@{e}"))
                .collect();
            for v in &actual_row.vars {
                if !expected.effect_vars.contains(v) {
                    missing.push(format!("@{}", self.hir.definition(*v).name.value));
                }
            }
            if actual_row.open {
                missing.push(if actual.is_direct_open() {
                    "@.. @no(ctl)".into()
                } else {
                    "@..".into()
                });
            }
            missing.sort();
            missing.dedup();
            if !missing.is_empty() {
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    format!(
                        "callable requires effect(s) {} not permitted by target signature",
                        missing.join(", ")
                    ),
                )
                .with_help(format!(
                    "handle {} before passing or add them to the target callable signature",
                    missing.join(", ")
                ));
            }
        }
        if !Self::callable_state_fits(actual, expected) {
            if actual.has_env() && !(expected.has_env() || expected.open_state) {
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    "callable with '&env' is not permitted by target signature without '&env' or '&..'",
                );
            }
            if expected.is_no_up() {
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    "target requires zero-capture '&no(up)' callable",
                );
            }
            if expected.is_detach() && !(actual.is_no_up() || actual.is_detach()) {
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    "target requires thread-detached '&detach' callable",
                );
            }
            if expected.is_up_mut() && actual.capture_level() > 3 {
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    "target requires exclusive '&up(mut)' callable without shared '^mut' captures",
                );
            }
            let bad_state: Vec<String> = actual
                .state
                .iter()
                .filter(|clause| !Self::state_clause_fits(&expected.state, clause))
                .map(|c| format!("&{c}"))
                .collect();
            let what = if actual.open_state {
                "open '&..'".to_owned()
            } else if bad_state.is_empty() {
                "incompatible state".to_owned()
            } else {
                bad_state.join(", ")
            };
            let mut diag = Diagnostic::error(
                Code::E0534,
                span,
                format!("callable state {what} is not permitted by target signature"),
            );
            if expected.state.contains(&crate::StateClause::UpRef)
                && actual.state.iter().any(crate::StateClause::has_writable_up)
            {
                diag = diag.with_help(
                    "target expects read-only '&up(ref)' state, but callable mutates or reassigns captured bindings",
                );
            }
            return diag;
        }
        if actual.result_mode != expected.result_mode
            && expected.result_mode != Mode::Via
            && !(actual.result_mode == Mode::New && expected.result_mode == Mode::Plain)
            && !(actual.result_mode == Mode::Via
                && expected.result_mode == Mode::Plain
                && self.via_inputs_all_plain(env, actual, expected))
        {
            let mut diag = Diagnostic::error(
                Code::E0534,
                span,
                format!(
                    "callable return mode mismatch: expected {:?}, found {:?}",
                    expected.result_mode, actual.result_mode
                ),
            );
            if expected.result_mode == Mode::New {
                diag = diag.with_help(
                    "target requires a freshly allocated '-> new' return; declare '-> new' on the function or pass an inline closure",
                );
            }
            return diag;
        }
        for (idx, (a, b)) in actual
            .parameters
            .iter()
            .zip(&expected.parameters)
            .enumerate()
        {
            let am = self.parameter_callable_mode(env, a);
            let bm = self.parameter_callable_mode(env, b);
            let is_writable_mode = matches!(am, Mode::Mut | Mode::Shared)
                || (am == Mode::Via && !matches!(bm, Mode::Plain | Mode::Ref));
            if !self.fits_nested(env, &b.ty, &a.ty) {
                let (passed, required) = mismatch_types(self.hir, &b.ty, &a.ty);
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    format!(
                        "callable parameter {} type mismatch: target passes {passed}, but callable requires {required}",
                        idx + 1,
                    ),
                );
            }
            if is_writable_mode
                && self.violates_mutable_refinement_invariance(
                    env,
                    &b.ty,
                    &a.ty,
                    lang_syntax::syntax::Mode::Shared,
                )
            {
                return Diagnostic::error(
                    Code::E0534,
                    span,
                    format!(
                        "callable mutable parameter {} violates refinement invariance",
                        idx + 1
                    ),
                );
            }
        }
        if !self.fits_nested(env, &actual.result, &expected.result) {
            let (expected_result, actual_result) =
                mismatch_types(self.hir, &expected.result, &actual.result);
            return Diagnostic::error(
                Code::E0534,
                span,
                format!(
                    "callable return type mismatch: expected {expected_result}, found {actual_result}"
                ),
            );
        }
        if !self.callable_preconditions_fit(actual, expected) {
            return Diagnostic::error(
                Code::E0534,
                span,
                "callable requires stronger parameter proof preconditions than the target signature guarantees",
            );
        }
        let forbid_effects_ok = if expected.forbid_all_effects {
            !actual_row.open && actual_row.concrete.is_empty() && actual_row.vars.is_empty()
        } else {
            expected.forbid_effects.iter().all(|forbid_eff| {
                let actual_forbids_it = actual.forbid_all_effects
                    || actual.forbid_effects.iter().any(|af| {
                        self.effect_covers(af, forbid_eff) || self.effect_covers(forbid_eff, af)
                    });
                let open_ok = !actual_row.open || actual_forbids_it;
                let concrete_ok = actual_row.concrete.iter().all(|eff| {
                    !self.effect_covers(forbid_eff, eff) && !self.effect_covers(eff, forbid_eff)
                });
                let vars_ok = actual_row.vars.is_empty() || actual_forbids_it;
                open_ok && concrete_ok && vars_ok
            })
        };
        if !forbid_effects_ok {
            return Diagnostic::error(
                Code::E0534,
                span,
                "callable does not satisfy `@no(...)` effect exclusions required by target signature",
            );
        }
        let param_modes: Vec<Mode> = expected
            .parameters
            .iter()
            .map(|p| self.parameter_callable_mode(env, p))
            .collect();
        if !expected.postconditions.is_empty()
            && !crate::proofs::export_proofs_entail_post(
                &expected.preconditions,
                &param_modes,
                &actual.postconditions,
                &expected.postconditions,
            )
        {
            return Diagnostic::error(
                Code::E0534,
                span,
                "callable return proof postconditions do not entail the target signature's postconditions",
            );
        }
        Diagnostic::error(
            Code::E0534,
            span,
            "callable is incompatible with the target signature",
        )
    }

    pub(crate) fn join(&mut self, env: &Env, span: Span, one: Ty, two: Ty) -> Ty {
        if matches!(one, Ty::Never) {
            two
        } else if matches!(two, Ty::Never) {
            self.normalize(&one)
        } else if self.fits(env, &two, &one) {
            self.normalize(&one)
                .join_callable_promises(&self.normalize(&two))
        } else if self.fits(env, &one, &two) {
            self.normalize(&two)
                .join_callable_promises(&self.normalize(&one))
        } else if env.ctx.phase != Phase::Runtime
            && matches!((&one, &two), (Ty::TypeValue(_), Ty::TypeValue(_)))
        {
            Ty::TypeValue(None)
        } else if env.ctx.phase != Phase::Runtime
            && matches!((&one, &two), (Ty::Entity(_), Ty::Entity(_)))
        {
            Ty::Entity(None)
        } else if let Some(joined_int) = self.join_int_refined(&one, &two) {
            joined_int
        } else {
            self.error(
                Code::E0301,
                span,
                format!(
                    "branch types {} and {} cannot join",
                    one.display(self.hir),
                    two.display(self.hir)
                ),
            );
            Ty::Unknown
        }
    }

    fn static_int_const_range(&self, ty: &Ty) -> Option<(Option<i128>, Option<i128>)> {
        let norm = self.normalize(ty);
        match &norm {
            Ty::Int => Some((None, None)),
            Ty::Literal(crate::Value::Int(n)) => {
                let v = num_traits::ToPrimitive::to_i128(n)?;
                Some((Some(v), Some(v)))
            }
            Ty::Refined(base, refs) if matches!(base.as_ref(), Ty::Int) => {
                let mut lo: Option<i128> = None;
                let mut hi: Option<i128> = None;
                for r in refs {
                    match r {
                        crate::TypeRefinement::IntRange {
                            lo: rlo,
                            hi: rhi,
                            inclusive,
                        } => {
                            if let Some(crate::BoundExpr::Const(v)) = rlo {
                                lo = Some(lo.map_or(*v, |cur| cur.max(*v)));
                            }
                            if let Some(crate::BoundExpr::Const(v)) = rhi {
                                let b = if *inclusive { *v } else { v.saturating_sub(1) };
                                hi = Some(hi.map_or(b, |cur| cur.min(b)));
                            }
                        }
                        crate::TypeRefinement::ValueUnion(members) => {
                            let mut u_lo = i128::MAX;
                            let mut u_hi = i128::MIN;
                            let mut all_int = !members.is_empty();
                            for m in members {
                                match m {
                                    crate::ValueUnionMember::Literal(crate::Value::Int(n))
                                        if let Some(v) = num_traits::ToPrimitive::to_i128(n) =>
                                    {
                                        u_lo = u_lo.min(v);
                                        u_hi = u_hi.max(v);
                                    }
                                    crate::ValueUnionMember::IntRange {
                                        lo: Some(crate::BoundExpr::Const(rl)),
                                        hi: Some(crate::BoundExpr::Const(rh)),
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
                                lo = Some(lo.map_or(u_lo, |cur| cur.max(u_lo)));
                                hi = Some(hi.map_or(u_hi, |cur| cur.min(u_hi)));
                            }
                        }
                        _ => {}
                    }
                }
                Some((lo, hi))
            }
            _ => None,
        }
    }

    fn join_int_refined(&self, one: &Ty, two: &Ty) -> Option<Ty> {
        let (lo1, hi1) = self.static_int_const_range(one)?;
        let (lo2, hi2) = self.static_int_const_range(two)?;
        let lo = match (lo1, lo2) {
            (Some(a), Some(b)) => Some(crate::BoundExpr::Const(a.min(b))),
            _ => None,
        };
        let hi = match (hi1, hi2) {
            (Some(a), Some(b)) => Some(crate::BoundExpr::Const(a.max(b))),
            _ => None,
        };
        if lo.is_none() && hi.is_none() {
            Some(Ty::Int)
        } else {
            Some(Ty::Refined(
                Box::new(Ty::Int),
                vec![crate::TypeRefinement::IntRange {
                    lo,
                    hi,
                    inclusive: true,
                }],
            ))
        }
    }

    /// Re-abstracts a branch result type `found` computed under a branch-local `meta` type
    /// refinement `local` (where `local.generics.values` maps type parameters like `T` to concrete
    /// types) back toward `target` (the outer expected or sibling branch type) without ever
    /// fabricating `Ty::Literal` or `Ty::Refined` predicates.
    pub(crate) fn reabstract_refined_ty(
        &mut self,
        env: &Env,
        local: &Env,
        found: &Ty,
        target: &Ty,
    ) -> Ty {
        if local.generics.values == env.generics.values {
            return found.clone();
        }
        self.reabstract_refined_ty_inner(env, local, found, target, true)
    }

    fn reabstract_refined_ty_inner(
        &mut self,
        env: &Env,
        local: &Env,
        found: &Ty,
        target: &Ty,
        covariant: bool,
    ) -> Ty {
        let found = self.normalize(found);
        let target = self.normalize(target);
        if matches!(found, Ty::Never | Ty::Unknown)
            || matches!(
                target,
                Ty::Never | Ty::Unknown | Ty::Infer(_) | Ty::Literal(_)
            )
        {
            return found;
        }
        if let Ty::Param(id) = target {
            if let Some(GenericValue::Type(refined)) = local.generics.values.get(&id).cloned()
                && env.generics.values.get(&id) != Some(&GenericValue::Type(refined.clone()))
            {
                let matches = if covariant {
                    self.fits(local, &found, &refined)
                } else {
                    self.equiv(local, &found, &refined)
                };
                if matches {
                    return Ty::Param(id);
                }
            }
            return found;
        }
        if let Ty::Refined(f_base, f_refs) = &found {
            let t_base = match &target {
                Ty::Refined(tb, _) => tb.as_ref(),
                other => other,
            };
            let lifted = self.reabstract_refined_ty_inner(env, local, f_base, t_base, covariant);
            return if lifted == **f_base {
                found
            } else {
                Ty::Refined(Box::new(lifted), f_refs.clone())
            };
        }
        if let Ty::Refined(t_base, _) = &target {
            return self.reabstract_refined_ty_inner(env, local, &found, t_base, covariant);
        }
        match (&found, &target) {
            (Ty::Adt(a), Ty::Adt(b))
                if a.definition == b.definition && a.arguments.len() == b.arguments.len() =>
            {
                let mut changed = false;
                let mut new_args = Vec::with_capacity(a.arguments.len());
                for (idx, (fa, ta)) in a.arguments.iter().zip(&b.arguments).enumerate() {
                    match (fa, ta) {
                        (GenericValue::Type(ft), GenericValue::Type(tt)) => {
                            let arg_cov = covariant && self.adt_param_is_covariant(local, a, idx);
                            let lifted =
                                self.reabstract_refined_ty_inner(env, local, ft, tt, arg_cov);
                            if lifted != *ft {
                                changed = true;
                            }
                            new_args.push(GenericValue::Type(lifted));
                        }
                        _ => new_args.push(fa.clone()),
                    }
                }
                if changed {
                    let mut updated = (**a).clone();
                    updated.arguments = new_args;
                    Ty::Adt(Arc::new(updated))
                } else {
                    found
                }
            }
            (Ty::Array(a), Ty::Array(b)) => {
                let item_cov =
                    covariant && a.mode == MemberMode::PLAIN && b.mode == MemberMode::PLAIN;
                let lifted = self.reabstract_refined_ty_inner(env, local, &a.ty, &b.ty, item_cov);
                if lifted != a.ty {
                    let mut m = (**a).clone();
                    m.ty = lifted;
                    Ty::Array(Box::new(m))
                } else {
                    found
                }
            }
            (Ty::Map(fk, fv), Ty::Map(tk, tv)) => {
                let lk = self.reabstract_refined_ty_inner(env, local, fk, tk, false);
                let val_cov =
                    covariant && fv.mode == MemberMode::PLAIN && tv.mode == MemberMode::PLAIN;
                let lv = self.reabstract_refined_ty_inner(env, local, &fv.ty, &tv.ty, val_cov);
                if lk != **fk || lv != fv.ty {
                    let mut m = (**fv).clone();
                    m.ty = lv;
                    Ty::Map(Box::new(lk), Box::new(m))
                } else {
                    found
                }
            }
            (Ty::Set(fe), Ty::Set(te)) => {
                let le = self.reabstract_refined_ty_inner(env, local, fe, te, false);
                if le != **fe {
                    Ty::Set(Box::new(le))
                } else {
                    found
                }
            }
            (Ty::Tuple(fa), Ty::Tuple(ta)) if fa.len() == ta.len() => {
                let mut changed = false;
                let mut out = Vec::with_capacity(fa.len());
                for (fm, tm) in fa.iter().zip(ta) {
                    let m_cov =
                        covariant && fm.mode == MemberMode::PLAIN && tm.mode == MemberMode::PLAIN;
                    let lifted =
                        self.reabstract_refined_ty_inner(env, local, &fm.ty, &tm.ty, m_cov);
                    if lifted != fm.ty {
                        changed = true;
                    }
                    let mut next = fm.clone();
                    next.ty = lifted;
                    out.push(next);
                }
                if changed { Ty::Tuple(out) } else { found }
            }
            (Ty::Record(fa, closed_a), Ty::Record(ta, _)) if fa.len() == ta.len() => {
                let mut changed = false;
                let mut out = std::collections::BTreeMap::new();
                for (k, fm) in fa {
                    let Some(tm) = ta.get(k) else {
                        return found;
                    };
                    let m_cov =
                        covariant && fm.mode == MemberMode::PLAIN && tm.mode == MemberMode::PLAIN;
                    let lifted =
                        self.reabstract_refined_ty_inner(env, local, &fm.ty, &tm.ty, m_cov);
                    if lifted != fm.ty {
                        changed = true;
                    }
                    let mut next = fm.clone();
                    next.ty = lifted;
                    out.insert(k.clone(), next);
                }
                if changed {
                    Ty::Record(out, *closed_a)
                } else {
                    found
                }
            }
            (Ty::Callable(fc), Ty::Callable(tc)) if fc.parameters.len() == tc.parameters.len() => {
                let mut changed = false;
                let mut params = Vec::with_capacity(fc.parameters.len());
                for (fp, tp) in fc.parameters.iter().zip(&tc.parameters) {
                    let lifted =
                        self.reabstract_refined_ty_inner(env, local, &fp.ty, &tp.ty, false);
                    if lifted != fp.ty {
                        changed = true;
                    }
                    let mut next = fp.clone();
                    next.ty = lifted;
                    params.push(next);
                }
                let res =
                    self.reabstract_refined_ty_inner(env, local, &fc.result, &tc.result, covariant);
                if res != fc.result {
                    changed = true;
                }
                if changed {
                    let mut next = (**fc).clone();
                    next.parameters = params;
                    next.result = res;
                    Ty::Callable(Arc::new(next))
                } else {
                    found
                }
            }
            _ => found,
        }
    }
}
