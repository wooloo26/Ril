use std::sync::Arc;

use lang_hir::{DefinitionKind, Intrinsic, StdType};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Expr, Mode};

use crate::ty::{
    Adt, AdtKind, Callable, GenericValue, Parameter, Ty,
    check::{Checker, Env, Phase, substitute, unknown_callable},
};

#[derive(Default)]
struct CloneProof {
    active: Vec<Arc<Adt>>,
    unresolved: bool,
}

impl Checker<'_> {
    pub(in crate::ty) fn primitive_type(
        &mut self,
        _env: &Env,
        name: &str,
        span: Span,
        callee: bool,
    ) -> Ty {
        match name {
            "bool" | "int" | "f64" | "str" | "bytes" | "never" | "Type" | "Set" | "Derived"
                if !callee =>
            {
                self.error(Code::E0319, span, "type value requires angle quotation");
                Ty::Unknown
            }
            _ => Ty::Unknown,
        }
    }

    fn check_derive_root(&mut self, env: &Env, ty: &Ty, span: Span, inline_closure: bool) {
        let mut ty = self.normalize(ty);
        if self.is_must_consume_ty(env, &ty) {
            self.error(
                Code::E0536,
                span,
                "derive cannot operate on a must-consume type",
            );
            return;
        }
        if self.is_value_ty(env, &ty) {
            self.error(
                Code::E0536,
                span,
                "derive requires a shared-object snapshot",
            );
            return;
        }
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &ty {
            if self.has_type_invariants(adt.definition) {
                let can_recheck = inline_closure && self.representation(env, adt).is_some();
                if !can_recheck {
                    self.error(
                        Code::E0536,
                        span,
                        "derive cannot mutate a type with a static invariant unless using an inline closure with accessible representation",
                    );
                    return;
                }
            }
            if !matches!(adt.kind, AdtKind::Nominal | AdtKind::Opaque) {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::ty::nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            let Some(representation) = self.representation(env, adt) else {
                break;
            };
            ty = self.normalize(&representation);
        }
        if ty.is_primitive_value() || matches!(ty, Ty::Callable(_) | Ty::Draft(_)) {
            self.error(
                Code::E0536,
                span,
                "derive requires a shared-object snapshot",
            );
        }
    }

    pub(in crate::ty) fn check_clone(&mut self, env: &Env, ty: &Ty, span: Span, can_defer: bool) {
        let mut proof = CloneProof::default();
        if self.nonclonable(env, ty, true, &mut proof) || proof.unresolved && !can_defer {
            self.error(Code::E0301, span, "clone requires a clonable shared object");
        } else if proof.unresolved {
            self.pending_clone_checks
                .push((env.clone(), ty.clone(), span));
        }
    }

    fn nonclonable(&mut self, env: &Env, ty: &Ty, root: bool, proof: &mut CloneProof) -> bool {
        let ty = self.normalize(ty);
        if root && (ty.is_primitive_value() || matches!(ty, Ty::Callable(_))) {
            return true;
        }
        match ty {
            Ty::Draft(_) | Ty::TypeValue(_) => true,
            Ty::Callable(c) if c.is_ctl => true,
            Ty::Param(id) => {
                // A type match can select one type from the declared domain.
                if let Some(GenericValue::Type(ty)) = env.generics.get(&id)
                    && *ty != Ty::Param(id)
                {
                    return self.nonclonable(env, ty, root, proof);
                }
                env.domains.get(&id).is_none_or(|domain| {
                    domain
                        .iter()
                        .any(|ty| self.nonclonable(env, ty, root, proof))
                })
            }
            Ty::Projection(..) => true,
            Ty::Infer(_) => {
                proof.unresolved = true;
                false
            }
            Ty::Adt(adt) => {
                if adt.is_linear {
                    return true;
                }
                if proof
                    .active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !crate::ty::nested_type_argument(outer, &adt))
                {
                    return false;
                }
                proof.active.push(Arc::clone(&adt));
                let invalid = match adt.kind {
                    AdtKind::Sum | AdtKind::OpaqueSum => self
                        .sum_variants(&adt)
                        .values()
                        .flatten()
                        .any(|ty| self.nonclonable(env, ty, false, proof)),
                    _ => self
                        .representation(env, &adt)
                        .is_some_and(|ty| self.nonclonable(env, &ty, root, proof)),
                };
                proof.active.pop();
                invalid
            }
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.nonclonable(env, &item.ty, false, proof)),
            Ty::Record(_, true) => true,
            Ty::Record(fields, false) => fields
                .values()
                .any(|field| self.nonclonable(env, &field.ty, false, proof)),
            Ty::Array(item) => self.nonclonable(env, &item.ty, false, proof),
            Ty::Map(key, item) => {
                self.nonclonable(env, &key, false, proof)
                    || self.nonclonable(env, &item.ty, false, proof)
            }
            _ => false,
        }
    }

    pub(super) fn primitive_call(
        &mut self,
        env: &mut Env,
        intrinsic: Option<Intrinsic>,
        name: &str,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if intrinsic == Some(Intrinsic::Derive)
            && let [base_arg, update] = args
        {
            let base = self.expr(env, base_arg.value, expected);
            let is_inline_closure = matches!(
                self.ast(env.file).expr(update.value).value,
                syntax::Expr::Closure { .. }
            );
            self.check_derive_root(env, &base, span, is_inline_closure);
            let callback = Ty::Callable(Arc::new(Callable {
                parameters: vec![Parameter {
                    label: None,
                    mode: Mode::Mut,
                    ty: Ty::Draft(Box::new(base.clone())),
                    optional: false,
                    is_meta: false,
                }],
                result: Ty::Unit,
                result_mode: Mode::Infer,
                open_state: true,
                direct_open_effects: true,
                ..unknown_callable()
            }));
            let mut cb_env = env.clone();
            if let syntax::Expr::Closure { params, .. } =
                &self.ast(env.file).expr(update.value).value
                && let Some(first_param) = params.first()
                && let Some(param_name) = &first_param.name
                && let Some(draft_id) = self.resolve(param_name.span)
            {
                let mut dbm = cb_env.refinements.dbm.clone();
                let target = crate::ty::dbm::Atom::Len(crate::ty::dbm::Place::local(draft_id));
                self.constrain_len_expr(env, &mut dbm, &target, base_arg.value);
                cb_env.refinements.dbm = dbm;
                self.seed_type_invariants(
                    &mut cb_env,
                    &crate::ty::dbm::Place::local(draft_id),
                    &base,
                );
            }
            let actual_cb = if env.phase == Phase::MetaValue
                && let syntax::Expr::Path(path) = &self.ast(env.file).expr(update.value).value
                && let Some(fn_id) = self.resolve(path.span)
                && self.hir.definition(fn_id).kind == DefinitionKind::Function
                && self.is_meta_fn(fn_id)
                && !self
                    .declare_function(fn_id)
                    .parameters
                    .iter()
                    .any(|p| p.is_meta)
            {
                let path = path.clone();
                let update_span = self.ast(env.file).expr(update.value).span;
                let fn_ty = self.path_expr(&mut cb_env, &path, Some(&callback), true);
                let fn_ty = if let Some(seg) = path.segments.last()
                    && !seg.arguments.is_empty()
                {
                    let generic =
                        self.call_argument_types(&mut cb_env, fn_id, &seg.arguments, path.span);
                    substitute(&fn_ty, &generic)
                } else {
                    fn_ty
                };
                self.types.insert(update_span, fn_ty.clone());
                self.require(&cb_env, update_span, &fn_ty, &callback);
                fn_ty
            } else {
                self.expect(&mut cb_env, update.value, &callback)
            };
            self.invalidate_live(
                env,
                Code::E0533,
                span,
                crate::ty::NarrowDropCause::OpenStateCall,
            );
            if !env.shadow {
                env.merge_effects_from(&cb_env);
                self.collect_open_callback_effects_seen(env, &callback, &actual_cb);
            }
            return base;
        }
        let context_arg = if intrinsic == Some(Intrinsic::Clone) {
            expected
        } else {
            None
        };
        let mut types = Vec::new();
        for arg in args {
            types.push(self.expr(env, arg.value, context_arg));
        }
        let first = types.first().cloned().unwrap_or(Ty::Unknown);
        let arity = match intrinsic {
            Some(
                Intrinsic::Len
                | Intrinsic::Clone
                | Intrinsic::Fields
                | Intrinsic::SumTags
                | Intrinsic::RecoverPanic
                | Intrinsic::UnwindCtl,
            ) => Some(1..=1),
            Some(Intrinsic::Derive) => Some(2..=2),
            _ => None,
        };
        if arity.is_some_and(|range| !range.contains(&args.len())) {
            self.error(
                Code::E0314,
                span,
                format!("invalid argument count for {name}"),
            );
        }
        match intrinsic {
            Some(Intrinsic::Len) => {
                if let Some(arg) = args.first()
                    && arg.mode != Mode::Plain
                {
                    let arg_span = self.ast(env.file).expr(arg.value).span;
                    if self.is_value_ty(env, &first) {
                        self.error(
                            Code::E0401,
                            arg_span,
                            "value-type argument cannot carry live authority",
                        );
                    } else if arg.mode != Mode::Ref {
                        self.error(Code::E0406, arg_span, "len accepts plain or ref access");
                    }
                }
                let len_target = match first.erased_base() {
                    Ty::Draft(inner) => inner.erased_base(),
                    other => other,
                };
                if !matches!(
                    &len_target,
                    Ty::Str | Ty::Bytes | Ty::Array(_) | Ty::Map(..) | Ty::Unknown | Ty::Param(_)
                ) && !len_target.is_set(self.hir)
                {
                    self.error(
                        Code::E0301,
                        span,
                        "len requires text, bytes, or a collection",
                    );
                }
                Ty::Int
            }
            Some(Intrinsic::Clone) => {
                self.check_clone(env, &first, span, true);
                first
            }
            Some(Intrinsic::UnwindCtl) => {
                if let Some(arg) = args.first() {
                    let arg_span = self.ast(env.file).expr(arg.value).span;
                    if arg.mode != Mode::Plain {
                        self.error(
                            Code::E0406,
                            arg_span,
                            "Ctl::unwind takes a plain ctl(...) continuation without an access mode",
                        );
                    }
                    let norm = self.normalize(&first);
                    if !matches!(&norm, Ty::Callable(c) if c.is_ctl)
                        && !matches!(norm, Ty::Unknown | Ty::Infer(_))
                    {
                        self.error(
                            Code::E0301,
                            arg_span,
                            "Ctl::unwind requires a ctl(...) continuation",
                        );
                    }
                }
                Ty::Unit
            }
            Some(Intrinsic::Derive) => first,
            Some(Intrinsic::RecoverPanic) => match self.normalize(&first) {
                Ty::Callable(call) if call.parameters.is_empty() => {
                    if args.first().is_some_and(|arg| {
                        !matches!(
                            self.ast(env.file).expr(arg.value).value,
                            Expr::Closure { .. }
                        )
                    }) && (call.open_effects
                        || call.direct_open_effects
                        || !call.effects.is_empty()
                        || !call.effect_vars.is_empty())
                    {
                        self.error(
                            Code::E0608,
                            span,
                            "panic action requires a closed empty effect set",
                        );
                    }
                    self.make_result(
                        call.result.clone(),
                        self.std_adt(StdType::PanicError, Vec::new()),
                    )
                }
                Ty::Callable(_) => {
                    self.error(
                        Code::E0314,
                        span,
                        "Panic::recover action must take zero arguments",
                    );
                    Ty::Unknown
                }
                Ty::Unknown | Ty::Infer(_) | Ty::Never => Ty::Unknown,
                _ => {
                    self.error(
                        Code::E0338,
                        span,
                        "Panic::recover requires a zero-argument callable",
                    );
                    Ty::Unknown
                }
            },
            _ => Ty::Unknown,
        }
    }
}
