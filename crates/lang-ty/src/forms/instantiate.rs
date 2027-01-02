use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{self, GenericArg, GenericParam, StmtKind, Type, TypeDefinition};

use crate::{
    Adt, AdtKind, Callable, GenericValue, Ty, Value,
    check::{Checker, Env, Phase},
    value::static_argument,
};

impl Checker<'_> {
    fn record_generic_argument(
        &mut self,
        env: &Env,
        formal: DefinitionId,
        actual: &GenericValue,
        span: Span,
    ) {
        if !env.flags.shadow
            && let GenericValue::Type(ty) = actual
        {
            self.generic_argument_sites
                .entry(formal)
                .or_default()
                .push((span, ty.clone()));
        }
    }

    /// Propagate requirements on abstract types through each forwarding
    /// layer after inference, independently of declaration order.
    pub(crate) fn validate_generic_requirements(
        &mut self,
        known: &std::collections::HashSet<DefinitionId>,
    ) -> bool {
        let mut needs_inference = false;
        let mut uses = std::mem::take(&mut self.generic_argument_sites);
        let mut work: Vec<_> = self.arithmetic_parameters.iter().copied().collect();
        let mut narrowed = std::collections::BTreeSet::new();
        while let Some(id) = work.pop() {
            for (span, ty) in uses.get(&id).into_iter().flatten() {
                match self.finalize(ty) {
                    Ty::Param(param) if self.arithmetic_parameters.insert(param) => {
                        work.push(param);
                    }
                    Ty::Refined(..) | Ty::Literal(_) => {
                        if !known.contains(&id)
                            && let Ty::Infer(var) = ty
                            && !self.infer.arithmetic_infers.contains(var)
                        {
                            needs_inference = true;
                        }
                        narrowed.insert(*span);
                    }
                    _ => {}
                }
            }
        }
        if needs_inference {
            return true;
        }
        for span in narrowed {
            self.diagnostics.push(Diagnostic::error(Code::E0306, span,
                "arithmetic returns the base scalar type and cannot guarantee this type argument's refinement")
                .with_help("use the base scalar type and prove the required range on the result"));
        }
        // Substituting a composite key may expose additional key parameters.
        let mut invalid = std::collections::BTreeSet::new();
        loop {
            let required: Vec<_> = uses
                .keys()
                .filter(|id| self.key_parameters.contains(id))
                .copied()
                .collect();
            if required.is_empty() {
                break;
            }
            for id in required {
                for (span, ty) in uses.remove(&id).into_iter().flatten() {
                    let actual = self.finalize(&ty);
                    let env = Env::new(span.file, self.hir.module_scope(span.file));
                    if !self.eligible_key(&env, &actual) {
                        invalid.insert(span);
                    }
                }
            }
        }
        for span in invalid {
            self.error(
                Code::E0328,
                span,
                "generic key argument does not support stable equality",
            );
        }
        false
    }

    pub(crate) fn type_arguments(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        params: &[GenericParam],
        args: &[GenericArg],
        span: Span,
    ) -> (Vec<GenericValue>, Env) {
        let def = self.hir.definition(id);
        let mut local = Env::new(def.name.span.file, def.scope);
        local.generics_mut().domains = env.generics.domains.clone();
        local.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();
        if args.len() > params.len() {
            self.error(Code::E0340, span, "too many generic arguments");
        }
        let declaration =
            def.stmt.and_then(
                |stmt| match &self.ast(def.name.span.file).stmt(stmt).value.kind {
                    StmtKind::Type(decl) => Some(decl),
                    _ => None,
                },
            );
        let is_type_fn =
            declaration.is_some_and(|decl| matches!(decl.definition, TypeDefinition::Function(..)));
        let transparent = declaration.is_some_and(|decl| {
            decl.kind == syntax::TypeKind::Alias
                && matches!(decl.definition, TypeDefinition::Data(_))
        });
        let creates_identity = declaration.is_some_and(|decl| {
            decl.is_nominal_type_fn()
                || decl.is_sum_type_fn()
                || (decl.kind != syntax::TypeKind::Alias
                    && matches!(decl.definition, TypeDefinition::Data(_)))
        });
        let prev_domain = env.flags.allow_domain;
        let prev_phase = env.ctx.phase;
        let prev_sym = env.flags.allow_symbolic_type_arg;
        let prev_bare = env.flags.allow_bare_type;
        if is_type_fn {
            env.ctx.phase = Phase::TypeEval;
            env.flags.allow_symbolic_type_arg = true;
            env.flags.allow_bare_type = true;
        } else {
            env.flags.allow_domain = false;
        }
        let mut values = Vec::new();
        for (index, param) in params.iter().enumerate() {
            let mut is_symbolic = false;
            let value = if let Some(arg) = args.get(index) {
                let sym = if is_type_fn {
                    self.try_symbolic_value_argument(env, param, arg)
                } else if transparent && super::is_value_generic_param(param) {
                    self.meta_bound_argument(env, &mut local, param, arg)
                } else {
                    None
                };
                if let Some(sym) = sym {
                    is_symbolic = true;
                    if let Some(param_id) = self.resolve(param.name.span) {
                        local
                            .generics_mut()
                            .sym_values
                            .insert(param_id, sym.clone());
                        if let crate::env::SymVal::Bound(b) = &sym {
                            let preds = self.lower_sym_param_guards(&local, param, b);
                            local.generics_mut().sym_param_preds.extend(preds);
                        }
                    }
                    GenericValue::Data(Value::Unit)
                } else {
                    self.generic_argument(env, param, arg, span)
                }
            } else if let Some(default) = &param.default {
                self.generic_argument(&mut local, param, default, span)
            } else {
                self.error(
                    Code::E0340,
                    span,
                    format!("missing generic argument {}", param.name.value),
                );
                GenericValue::Type(Ty::Unknown)
            };
            if !is_symbolic {
                if creates_identity
                    && matches!(&value, GenericValue::Data(v) if v.contains_closure())
                {
                    self.error(
                        Code::E0816,
                        span,
                        "a static closure cannot determine nominal identity",
                    );
                }
                if let Some(param_id) = self.resolve(param.name.span) {
                    self.record_generic_argument(env, param_id, &value, span);
                    local.generics_mut().values.insert(param_id, value.clone());
                }
                if let GenericValue::Type(actual) = &value {
                    let actual = self.normalize(actual);
                    self.check_domain_bound(env, &mut local, param, &actual, span);
                }
                self.validate_static_checks(&mut local, param, &value, span);
            }
            values.push(value);
        }
        env.flags.allow_domain = prev_domain;
        env.ctx.phase = prev_phase;
        env.flags.allow_symbolic_type_arg = prev_sym;
        env.flags.allow_bare_type = prev_bare;
        (values, local)
    }

    /// An alias has no nominal identity. Its integer parameter may stand
    /// for an expression over pending meta inputs in an erased length/range.
    fn meta_bound_argument(
        &mut self,
        env: &Env,
        local: &mut Env,
        param: &GenericParam,
        arg: &GenericArg,
    ) -> Option<crate::env::SymVal> {
        let GenericArg::Value(expr) = arg else {
            return None;
        };
        let ast = self.ast(env.ctx.file);
        if !matches!(
            ast.expr(*expr).value,
            syntax::Expr::Block { .. } | syntax::Expr::Path(_)
        ) {
            return None;
        }
        let free = self.static_free_values(env.ctx.file, *expr);
        if !free.iter().any(|id| {
            self.staging.meta_parameters.contains(id) && !env.generics.values.contains_key(id)
        }) || free.iter().any(|id| {
            !self.staging.meta_parameters.contains(id) && !env.generics.values.contains_key(id)
        }) {
            return None;
        }
        let expected = self.value_generic_param_type(local, param)?;
        if !matches!(expected.base_ty(), Ty::Int) {
            return None;
        }
        let mut check = self.static_block_env(env, &expected);
        check.flags.static_boundary = Some(ast.expr(*expr).span);
        self.expect(&mut check, *expr, &expected);
        Some(crate::env::SymVal::Bound(self.lower_bound_expr(env, *expr)))
    }

    fn try_symbolic_value_argument(
        &mut self,
        env: &Env,
        param: &GenericParam,
        arg: &GenericArg,
    ) -> Option<crate::env::SymVal> {
        if param.is_effect
            || !param
                .name
                .value
                .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        {
            return None;
        }
        let expects_special = param.bound.first().is_some_and(|&bound| {
            matches!(
                &self.ast(param.name.span.file).ty(bound).value,
                Type::TypeValue(_)
            ) || matches!(
                &self.ast(param.name.span.file).ty(bound).value,
                Type::Named(path)
                    if path.segments.last().is_some_and(|seg| {
                        matches!(seg.name.value.as_str(), "Slot" | "Access")
                    })
            )
        });
        if expects_special {
            return None;
        }
        match arg {
            GenericArg::Value(expr) => {
                // Ground constants still take the fast concrete path.
                let mut meta_env = env.clone();
                meta_env.ctx.phase = Phase::MetaValue;
                if self.evaluate_static(&meta_env, *expr).is_ok() {
                    return None;
                }
                let sym = self.lower_sym_val(env, *expr)?;
                Some(sym)
            }
            GenericArg::Type(ty_id) => {
                if let Type::Named(path) = &self.ast(env.ctx.file).ty(*ty_id).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if let Some(crate::env::SymVal::Bound(b)) = env.generics.sym_values.get(&id) {
                        return Some(crate::env::SymVal::Bound(b.clone()));
                    }
                    if let Some(GenericValue::Data(_)) = env.generics.values.get(&id) {
                        return None;
                    }
                    if self.hir.is_erased_index(id)
                        || matches!(
                            self.hir.definition(id).kind,
                            DefinitionKind::Local | DefinitionKind::Generic
                        )
                    {
                        return Some(crate::env::SymVal::Bound(crate::BoundExpr::Place(
                            crate::solver::Place::local(id),
                            0,
                        )));
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn lower_sym_param_guards(
        &mut self,
        local: &Env,
        param: &GenericParam,
        bound: &crate::BoundExpr,
    ) -> Vec<crate::solver::ProofPred<crate::RefinementAtom>> {
        use crate::RefinementAtom;
        use crate::solver::ProofPred;
        let mut out = Vec::new();
        let subj = RefinementAtom::Bound(bound.clone());
        let def_file = param.name.span.file;
        let ast = self.ast(def_file);
        let param_guards: Vec<syntax::Path> = ast
            .generic_param_named_guards(param)
            .into_iter()
            .cloned()
            .collect();
        for guard in &param_guards {
            if let Some(tf_id) = self.hir.resolve_static_proof_guard(guard) {
                let gdef = self.hir.definition(tf_id);
                if let Some(stmt) = gdef.stmt
                    && let StmtKind::Type(decl) =
                        &self.ast(gdef.name.span.file).stmt(stmt).value.kind
                    && decl.kind == syntax::TypeKind::Alias
                    && let TypeDefinition::Data(target_ty) = &decl.definition
                {
                    let mut alias_env = Env::new(gdef.name.span.file, gdef.scope);
                    let resolved = self.type_expr(&mut alias_env, *target_ty);
                    if let Ty::Refined(_, refs) = self.normalize(&resolved) {
                        for r in refs {
                            if let crate::TypeRefinement::IntRange { lo, hi, inclusive } = r {
                                if let Some(crate::BoundExpr::Const(lo_c)) = lo
                                    && let Some(neg) = lo_c.checked_neg()
                                {
                                    out.push(ProofPred::diff_le(None, Some(subj.clone()), neg));
                                }
                                if let Some(crate::BoundExpr::Const(hi_c)) = hi {
                                    let b = if inclusive {
                                        Some(hi_c)
                                    } else {
                                        hi_c.checked_sub(1)
                                    };
                                    if let Some(ub) = b {
                                        out.push(ProofPred::diff_le(Some(subj.clone()), None, ub));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Also handle range bounds like `r: 0..` on value params.
        for &b_ty in &param.bound {
            if let Type::Range {
                start,
                end,
                inclusive,
            } = &ast.ty(b_ty).value
            {
                if let Some(s) = start
                    && let crate::BoundExpr::Const(c) = self.lower_bound_expr(local, *s)
                    && let Some(neg) = c.checked_neg()
                {
                    out.push(ProofPred::diff_le(None, Some(subj.clone()), neg));
                }
                if let Some(e) = end
                    && let crate::BoundExpr::Const(c) = self.lower_bound_expr(local, *e)
                {
                    let ub = if *inclusive {
                        Some(c)
                    } else {
                        c.checked_sub(1)
                    };
                    if let Some(ub) = ub {
                        out.push(ProofPred::diff_le(Some(subj.clone()), None, ub));
                    }
                }
            }
        }
        out
    }

    pub(crate) fn generic_argument(
        &mut self,
        env: &mut Env,
        param: &GenericParam,
        arg: &GenericArg,
        span: Span,
    ) -> GenericValue {
        if param.is_effect {
            let GenericArg::Effect(paths, _arg_span) = arg else {
                self.error(
                    Code::E0306,
                    span,
                    "effect row parameter requires '@Eff' or '@' syntax",
                );
                return GenericValue::Effects(crate::EffectRow::default());
            };
            let row = self.effect_row_from_paths(env, paths);
            let norm = self.normalize_effect_row(&row);
            return GenericValue::Effects(norm);
        }
        let mode_param_kind = param.bound.first().and_then(|&bound| {
            let Type::Named(path) = &self.ast(param.name.span.file).ty(bound).value else {
                return None;
            };
            let id = self.resolve(path.span)?;
            match self.hir.std_type(id) {
                Some(lang_hir::StdType::Slot) => Some(lang_hir::StdType::Slot),
                Some(lang_hir::StdType::Access) => Some(lang_hir::StdType::Access),
                _ => None,
            }
        });
        if let Some(kind) = mode_param_kind {
            let tag = match arg {
                GenericArg::Mode(storage) => {
                    let mm = self.member_mode(env, storage);
                    match kind {
                        lang_hir::StdType::Slot => {
                            if mm.mode != lang_syntax::syntax::Mode::Plain {
                                self.error(
                                    Code::E0306,
                                    span,
                                    "Slot parameter expects 'let', 'var', 'Slot::Let', or 'Slot::Var'",
                                );
                            }
                            Some(Value::Tag(
                                if mm.variable { "Var" } else { "Let" }.into(),
                                Vec::new(),
                            ))
                        }
                        lang_hir::StdType::Access => {
                            if mm.variable {
                                self.error(
                                    Code::E0356,
                                    span,
                                    "Access parameter cannot carry 'var'",
                                );
                            }
                            let name = match mm.mode {
                                lang_syntax::syntax::Mode::Ref => "Ref",
                                lang_syntax::syntax::Mode::Mut => "Mut",
                                lang_syntax::syntax::Mode::Shared => "SharedMut",
                                _ => "Immutable",
                            };
                            Some(Value::Tag(name.into(), Vec::new()))
                        }
                        _ => None,
                    }
                }
                GenericArg::Type(ty) => {
                    if let Type::Named(path) = &self.ast(env.ctx.file).ty(*ty).value {
                        self.resolve_mode_path_value(env, path)
                            .filter(|v| match kind {
                                lang_hir::StdType::Slot => Self::value_as_slot(v).is_some(),
                                lang_hir::StdType::Access => Self::value_as_access(v).is_some(),
                                _ => false,
                            })
                    } else {
                        None
                    }
                }
                GenericArg::Value(expr) => {
                    let mut meta_env = env.clone();
                    meta_env.ctx.phase = Phase::MetaValue;
                    self.eval_root(&meta_env, *expr, true)
                        .filter(|v| match kind {
                            lang_hir::StdType::Slot => Self::value_as_slot(v).is_some(),
                            lang_hir::StdType::Access => Self::value_as_access(v).is_some(),
                            _ => false,
                        })
                }
                GenericArg::Effect(..) => None,
            };
            if let Some(data) = tag {
                return GenericValue::Data(data);
            }
            self.error(
                Code::E0306,
                span,
                if kind == lang_hir::StdType::Slot {
                    "Slot parameter requires Slot::Let, Slot::Var, 'let', or 'var'"
                } else {
                    "Access parameter requires Access::Immut/Ref/Mut/SharedMut or 'mut'/'^mut'/'ref'"
                },
            );
            return GenericValue::Data(Value::Unit);
        }
        if param
            .name
            .value
            .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        {
            let evaluated = match arg {
                GenericArg::Value(expr) => {
                    let arg = self.ast(env.ctx.file).expr(*expr);
                    if matches!(arg.value, syntax::Expr::Block { .. }) {
                        let mut formal_env = Env::new(
                            param.name.span.file,
                            self.hir.module_scope(param.name.span.file),
                        );
                        formal_env.ctx.phase = Phase::TypeEval;
                        formal_env.generics = env.generics.clone();
                        let expected = self
                            .value_generic_param_type(&mut formal_env, param)
                            .unwrap_or(Ty::Unknown);
                        let mut local = self.static_block_env(env, &expected);
                        local.flags.static_boundary = Some(arg.span);
                        self.expect(&mut local, *expr, &expected);
                        // A predicate is consumed only by the static evaluator,
                        // never by the runtime constant table.
                        let value = self.evaluate_static(&local, *expr);
                        if matches!(expected, Ty::TypeFn { .. }) {
                            match value {
                                Ok(v @ Value::Closure(_)) => Some(v),
                                other => self.finish_eval_unrecorded(arg.span, other, true),
                            }
                        } else {
                            self.finish_eval_unrecorded(arg.span, value, true)
                        }
                    } else {
                        let mut meta_env = env.clone();
                        meta_env.ctx.phase = Phase::MetaValue;
                        self.eval_root(&meta_env, *expr, true)
                    }
                }
                GenericArg::Type(ty) => {
                    let expects_type_value = param.bound.first().is_some_and(|&bound| {
                        matches!(
                            &self.ast(param.name.span.file).ty(bound).value,
                            Type::TypeValue(_)
                        )
                    });
                    if expects_type_value {
                        Some(Value::Type(Box::new(self.type_expr(env, *ty))))
                    } else if let Some((cid, cspan)) = self.constant_in_type_arg(env.ctx.file, *ty)
                    {
                        self.eval_constant_def(env, cid, cspan)
                    } else {
                        None
                    }
                }
                GenericArg::Mode(_) | GenericArg::Effect(..) => None,
            };
            if let Some(data) = evaluated {
                GenericValue::Data(static_argument(data))
            } else {
                self.error(
                    Code::E0323,
                    span,
                    "value parameter requires a static value of its declared kind",
                );
                GenericValue::Data(Value::Unit)
            }
        } else {
            GenericValue::Type(self.type_argument(env, arg))
        }
    }

    fn value_expr_to_type_argument(
        &mut self,
        env: &mut Env,
        expr: lang_syntax::syntax::ExprId,
    ) -> Option<Ty> {
        let expr_node = self.ast(env.ctx.file).expr(expr);
        let span = expr_node.span;
        match &expr_node.value {
            syntax::Expr::Literal(lit) => match super::super::literal(lit) {
                Ok(val @ (Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Bytes(_))) => {
                    Some(Ty::Literal(val))
                }
                Ok(Value::F64(_)) => {
                    self.error(
                        Code::E0318,
                        span,
                        "f64 literal types are not allowed; use f64 with a refinement such as `f64 |> Finite`",
                    );
                    Some(Ty::Unknown)
                }
                _ => None,
            },
            syntax::Expr::Unary { op, value } if op.value == "-" => {
                if let syntax::Expr::Literal(lit) = &self.ast(env.ctx.file).expr(*value).value
                    && let Ok(Value::Int(n)) = super::super::literal(lit)
                {
                    return Some(Ty::Literal(Value::Int(-n)));
                }
                None
            }
            syntax::Expr::Range {
                start,
                end,
                inclusive,
            } => {
                if self.range_endpoints_are_f64(env, *start, *end) {
                    let lo = start.map(|e| self.resolve_float_bound_expr(env, e));
                    let hi = end.map(|e| self.resolve_float_bound_expr(env, e));
                    Some(Ty::Refined(
                        Box::new(Ty::F64),
                        vec![crate::TypeRefinement::FloatRange {
                            lo,
                            hi,
                            inclusive: *inclusive,
                        }],
                    ))
                } else {
                    let lo = start.map(|e| self.resolve_bound_expr(env, e));
                    let hi = end.map(|e| self.resolve_bound_expr(env, e));
                    Some(Ty::Refined(
                        Box::new(Ty::Int),
                        vec![crate::TypeRefinement::IntRange {
                            lo,
                            hi,
                            inclusive: *inclusive,
                        }],
                    ))
                }
            }
            syntax::Expr::Tuple(items) => {
                let mut members = Vec::with_capacity(items.len());
                for &item in items {
                    let ty = self.value_expr_to_type_argument(env, item)?;
                    members.push(crate::Member::plain(ty));
                }
                Some(Ty::Tuple(members))
            }
            syntax::Expr::Map(entries) if entries.len() == 1 => {
                let (k_expr, v_expr) = *entries.first()?;
                let k_ty = self.value_expr_to_type_argument(env, k_expr)?;
                let v_ty = self.value_expr_to_type_argument(env, v_expr)?;
                Some(Ty::Map(
                    Box::new(k_ty),
                    Box::new(crate::Member::plain(v_ty)),
                ))
            }
            syntax::Expr::Quote(_) => None,
            syntax::Expr::Raw { base, safe: false } => {
                let base_ty = self.value_expr_to_type_argument(env, *base)?;
                Some(self.unwrap_raw_ty(env, &base_ty, span))
            }
            syntax::Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let member = member.clone();
                let base_node = self.ast(env.ctx.file).expr(*base);
                let base_span = base_node.span;
                if let syntax::Expr::Raw {
                    base: raw_base,
                    safe: false,
                } = base_node.value
                    && let Some(raw_ty) = self.value_expr_to_type_argument(env, raw_base)
                {
                    return Some(
                        self.project_raw_nominal(env, &raw_ty, &member, base_span, span, true)
                            .1,
                    );
                }
                if let Some(base_ty) = self.value_expr_to_type_argument(env, *base) {
                    return Some(self.project_with_base_end(
                        env,
                        &member,
                        &base_ty,
                        span,
                        Some(base_span.end),
                        true,
                    ));
                }
                self.type_value_expr_as_ty(env, expr)
            }
            _ => self.type_value_expr_as_ty(env, expr),
        }
    }

    fn type_value_expr_as_ty(
        &mut self,
        env: &Env,
        expr: lang_syntax::syntax::ExprId,
    ) -> Option<Ty> {
        if matches!(
            self.ast(env.ctx.file).expr(expr).value,
            syntax::Expr::Block { .. }
        ) {
            return self.type_block(env, expr);
        }
        let mut local = env.clone();
        local.ctx.phase = Phase::TypeEval;
        if let Some(Value::Type(ty)) = self.eval_root(&local, expr, false) {
            return Some(*ty);
        }
        let mut probe = local.clone();
        probe.flags.shadow = true;
        let ty = self.expr(&mut probe, expr, None);
        match self.normalize(&ty) {
            Ty::TypeValue(Some(inner)) => {
                let _ = self.expr(&mut local, expr, None);
                Some(*inner)
            }
            Ty::TypeValue(None) => {
                let _ = self.expr(&mut local, expr, None);
                Some(Ty::Unknown)
            }
            _ => None,
        }
    }

    pub(crate) fn type_argument(&mut self, env: &mut Env, arg: &GenericArg) -> Ty {
        if let Some(ty) = arg.as_type_id() {
            self.type_expr(env, ty)
        } else if let GenericArg::Value(expr) = arg {
            let expr_node = self.ast(env.ctx.file).expr(*expr);
            let span = expr_node.span;
            let is_quote = matches!(expr_node.value, syntax::Expr::Quote(_));
            if let Some(ty) = self.value_expr_to_type_argument(env, *expr) {
                return ty;
            }
            self.error(
                Code::E0306,
                span,
                if is_quote {
                    "type parameter requires a type directly, not a quoted '<T>' value"
                } else {
                    "type parameter requires type syntax"
                },
            );
            Ty::Unknown
        } else {
            let span = match arg {
                GenericArg::Value(expr) => self.ast(env.ctx.file).expr(*expr).span,
                GenericArg::Mode(_) => self
                    .ast(env.ctx.file)
                    .items
                    .first()
                    .map_or(Span::new(env.ctx.file, 0, 0), |&id| {
                        self.ast(env.ctx.file).stmt(id).span
                    }),
                GenericArg::Effect(_, span) => *span,
                GenericArg::Type(_) => {
                    lang_source::ice!("type argument was already handled")
                }
            };
            self.error(Code::E0306, span, "type parameter requires type syntax");
            Ty::Unknown
        }
    }

    pub(crate) fn instantiate_adt(&self, adt: &Adt) -> Env {
        let def = self.hir.definition(adt.definition);
        let mut env = Env::new(def.name.span.file, def.scope);
        if let Some(stmt) = def.stmt
            && let StmtKind::Type(decl) = &self.ast(env.ctx.file).stmt(stmt).value.kind
        {
            for (param, arg) in decl.type_params().iter().zip(&adt.arguments) {
                if let Some(id) = self.resolve(param.name.span) {
                    env.generics_mut().values.insert(id, arg.clone());
                }
            }
        }
        env
    }

    pub(crate) fn unwrap_wrapper(&mut self, env: &Env, ty: &Ty) -> Ty {
        let mut cur = self.normalize(ty);
        let mut active: Vec<Arc<Adt>> = Vec::new();
        loop {
            if let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
                continue;
            }
            if let Ty::Param(id) = &cur
                && let Some(GenericValue::Type(specialized)) = env.generics.values.get(id)
                && *specialized != cur
            {
                cur = self.normalize(specialized);
                continue;
            }
            let Ty::Adt(adt) = &cur else {
                break;
            };
            if adt.kind != AdtKind::Nominal {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            if self.hir.unit_constructor(adt.definition) {
                return Ty::Unit;
            }
            let Some(rep) = self.representation(env, adt) else {
                break;
            };
            cur = self.normalize(&rep);
        }
        cur
    }

    pub(crate) fn ctl_adt(&self, inner: Ty) -> Ty {
        let Some(id) = self.hir.std_type_id(lang_hir::StdType::Ctl) else {
            return Ty::Unknown;
        };
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return Ty::Unknown;
        };
        let lang_syntax::syntax::StmtKind::Type(decl) =
            &self.ast(def.name.span.file).stmt(stmt).value.kind
        else {
            return Ty::Unknown;
        };
        self.adt(id, decl, vec![GenericValue::Type(inner)])
    }

    pub(crate) fn extract_ctl_callable(&mut self, ty: &Ty) -> Option<Arc<Callable>> {
        let norm = self.normalize(ty);
        let Ty::Adt(adt) = norm.base_ty() else {
            return None;
        };
        if !self.hir.is_ctl_type(adt.definition) {
            return None;
        }
        let Some(GenericValue::Type(inner)) = adt.arguments.first() else {
            return None;
        };
        match self.normalize(inner) {
            Ty::Callable(cb) => Some(cb),
            _ => None,
        }
    }

    pub(crate) fn is_ctl_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        let mut cur = self.normalize(ty);
        let mut active: Vec<Arc<Adt>> = Vec::new();
        loop {
            if let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
                continue;
            }
            if let Ty::Param(id) = &cur
                && let Some(GenericValue::Type(specialized)) = env.generics.values.get(id)
                && *specialized != cur
            {
                cur = self.normalize(specialized);
                continue;
            }
            let Ty::Adt(adt) = &cur else {
                return false;
            };
            if self.hir.is_ctl_type(adt.definition) {
                return true;
            }
            if adt.kind != AdtKind::Nominal {
                return false;
            }
            if self
                .guards
                .must_consume_active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                return false;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                return false;
            }
            if self.hir.unit_constructor(adt.definition) {
                return false;
            }
            active.push(Arc::clone(adt));
            self.guards.must_consume_active.push(Arc::clone(adt));
            let rep = self.representation(env, adt);
            self.guards.must_consume_active.pop();
            let Some(rep) = rep else {
                return false;
            };
            cur = self.normalize(&rep);
        }
    }

    pub(crate) fn is_linear_root_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        if self.is_ctl_ty(env, ty) {
            return true;
        }
        let mut cur = self.normalize(ty);
        let mut active: Vec<Arc<Adt>> = Vec::new();
        loop {
            if let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
                continue;
            }
            if let Ty::Param(id) = &cur
                && let Some(GenericValue::Type(specialized)) = env.generics.values.get(id)
                && *specialized != cur
            {
                cur = self.normalize(specialized);
                continue;
            }
            if let Ty::Callable(cb) = &cur {
                return cb.is_linear;
            }
            let Ty::Adt(adt) = &cur else {
                break;
            };
            if adt.is_linear || self.imported.must_consume.contains(&adt.definition) {
                return true;
            }
            if adt.kind != AdtKind::Nominal {
                break;
            }
            if self
                .guards
                .must_consume_active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            if self.hir.unit_constructor(adt.definition) {
                return false;
            }
            self.guards.must_consume_active.push(Arc::clone(adt));
            let rep = self.representation(env, adt);
            self.guards.must_consume_active.pop();
            let Some(rep) = rep else {
                break;
            };
            cur = self.normalize(&rep);
        }
        false
    }

    pub(crate) fn is_non_writable_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        self.is_writable_ty(env, ty) == Some(false)
    }

    pub(crate) fn parameter_callable_mode(
        &mut self,
        env: &Env,
        param: &crate::Parameter,
    ) -> lang_syntax::syntax::Mode {
        let non_writable = self.is_non_writable_ty(env, &param.ty)
            && !(self.is_linear_root_ty(env, &param.ty) && !self.is_no_borrow_ty(env, &param.ty));
        param.callable_mode_with(non_writable)
    }

    pub(crate) fn representation(&mut self, _env: &Env, adt: &Adt) -> Option<Ty> {
        let is_dependent = self.adts.dependent_adts.contains(&adt.definition);
        if is_dependent {
            let norm_args = self.finalize_generic_values(&adt.arguments);
            if let Some(entries) = self.adts.instantiated_nominal_layouts.get(&adt.definition)
                && let Some((_, cached)) = entries.iter().find(|(args, _)| *args == norm_args)
            {
                let rep = cached.clone();
                return (rep != Ty::Adt(Arc::new(adt.clone()))).then_some(rep);
            }
        } else if let Some(layout) = self.adts.nominal_layouts.get(&adt.definition).cloned() {
            if adt.arguments.is_empty() {
                return (layout != Ty::Adt(Arc::new(adt.clone()))).then_some(layout);
            }
            let def = self.hir.definition(adt.definition);
            if let Some(stmt) = def.stmt
                && let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind
                && adt
                    .arguments
                    .iter()
                    .all(|a| matches!(a, GenericValue::Type(_)))
            {
                let args: HashMap<DefinitionId, GenericValue> = decl
                    .generics
                    .iter()
                    .zip(&adt.arguments)
                    .filter_map(|(param, value)| {
                        let id = self.hir.resolve(param.name.span)?.definition()?;
                        Some((id, value.clone()))
                    })
                    .collect();
                let rep = self.substitute_ty(&layout, &args);
                return (rep != Ty::Adt(Arc::new(adt.clone()))).then_some(rep);
            }
        }
        if self
            .guards
            .rep_active
            .iter()
            .rev()
            .find(|outer| outer.definition == adt.definition)
            .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
        {
            return None;
        }
        self.guards.rep_active.push(Arc::new(adt.clone()));
        let mut scope = self.instantiate_adt(adt);
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            self.guards.rep_active.pop();
            return None;
        };
        let StmtKind::Type(decl) = &self.ast(scope.ctx.file).stmt(stmt).value.kind else {
            self.guards.rep_active.pop();
            return None;
        };
        let out = match decl.definition {
            TypeDefinition::Data(ty) => {
                self.nominal_fields(&mut scope, decl);
                let rep = self.type_expr(&mut scope, ty);
                (rep != Ty::Adt(Arc::new(adt.clone()))).then_some(rep)
            }
            TypeDefinition::Function(_, lang_syntax::syntax::TypeFnReturn::Nominal, body) => {
                let has_unresolved = adt.arguments.iter().any(
                    |v| matches!(v, GenericValue::Type(ty) if ty.has_unresolved_static_type()),
                );
                let evaluated = if has_unresolved {
                    self.eval_type_fn_symbolic(&mut scope, body, def.name.span)
                } else {
                    scope.ctx.phase = Phase::TypeEval;
                    match self.evaluate_static(&scope, body) {
                        Ok(Value::Type(ty)) => *ty,
                        _ => Ty::Unknown,
                    }
                };
                let rep = match evaluated {
                    Ty::Refined(inner, _) => *inner,
                    other => other,
                };
                if rep == Ty::Unknown || rep == Ty::Adt(Arc::new(adt.clone())) {
                    None
                } else {
                    if matches!(rep.erased_base(), Ty::Record(..)) {
                        self.adts.record_adts.insert(adt.definition);
                    }
                    if decl.rep_vis.is_sealed()
                        && !decl.is_linear
                        && self.is_must_consume_ty(&scope, &rep)
                    {
                        self.error(
                            Code::E0625,
                            def.name.span,
                            "sealed type wrapping a must-consume payload must be declared 'linear type nom' or 'linear type sum'",
                        );
                    }
                    Some(rep)
                }
            }
            TypeDefinition::Unit => Some(Ty::Unit),
            TypeDefinition::Sealed | TypeDefinition::BuiltinFunction(..) => None,
            _ => None,
        };
        self.guards.rep_active.pop();
        if is_dependent
            && let Some(ref rep) = out
            && crate::check::Checker::has_concrete_args(&adt.arguments)
        {
            let norm_args = self.finalize_generic_values(&adt.arguments);
            let mut entries = self
                .adts
                .instantiated_nominal_layouts
                .get(&adt.definition)
                .cloned()
                .unwrap_or_default();
            if let Some((_, existing)) = entries.iter_mut().find(|(a, _)| *a == norm_args) {
                *existing = rep.clone();
            } else {
                entries.push((norm_args, rep.clone()));
            }
            self.adts
                .instantiated_nominal_layouts
                .insert(adt.definition, entries);
        }
        out
    }

    pub(crate) fn validate_generic_uses(
        &mut self,
        caller: &Env,
        id: DefinitionId,
        supplied: &HashMap<DefinitionId, GenericValue>,
        span: Span,
    ) {
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else { return };
        let StmtKind::Function(function) = &self.ast(def.name.span.file).stmt(stmt).value.kind
        else {
            return;
        };
        let mut local = Env::new(def.name.span.file, def.scope);
        local.ctx.caller_scope = Some(caller.effective_scope());
        local.ctx.error_span = Some(caller.ctx.error_span.unwrap_or(span));
        local.generics_mut().domains = caller.generics.domains.clone();
        local.generics_mut().assumed_guards = caller.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = caller.generics.pattern_narrowed.clone();
        local.generics_mut().values.clone_from(supplied);
        for param in &function.generics {
            let Some(definition) = self.resolve(param.name.span) else {
                continue;
            };
            if let Some(argument) = supplied.get(&definition) {
                self.record_generic_argument(caller, definition, argument, span);
                self.validate_static_checks(&mut local, param, argument, span);
            }
            if let Some(GenericValue::Type(actual)) = supplied.get(&definition) {
                let mut actual = self.normalize(actual);
                if let Ty::Infer(var) = actual
                    && self.infer.never_unified.contains(&var)
                {
                    self.bind_variable(var, &Ty::Never);
                    actual = Ty::Never;
                }
                if caller.ctx.phase == Phase::Runtime
                    && !function.is_meta
                    && actual.contains_fragment()
                {
                    self.error(
                        Code::E0816,
                        span,
                        "runtime specializations cannot carry code fragments",
                    );
                    continue;
                }
                let diags_before = self.diagnostics.len();
                self.check_domain_bound(caller, &mut local, param, &actual, span);
                if self.diagnostics.len() == diags_before
                    && matches!(actual, Ty::Infer(_))
                    && !matches!(actual, Ty::Infer(id) if self.is_float_infer(id))
                    && !param
                        .name
                        .value
                        .starts_with(|c: char| c.is_ascii_lowercase())
                {
                    self.error(
                        Code::E0344,
                        span,
                        format!("could not infer generic parameter {}", param.name.value),
                    );
                }
            }
        }
    }

    pub(crate) fn validate_type_generic_uses(
        &mut self,
        caller: &Env,
        id: DefinitionId,
        args: &[GenericValue],
        span: Span,
    ) {
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else { return };
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return;
        };
        let mut supplied = HashMap::new();
        for (param, arg) in decl.generics.iter().zip(args) {
            if let Some(pid) = self.resolve(param.name.span) {
                let norm_arg = match arg {
                    GenericValue::Type(t) => GenericValue::Type(self.normalize(t)),
                    other => other.clone(),
                };
                supplied.insert(pid, norm_arg);
            }
        }
        let mut local = Env::new(def.name.span.file, def.scope);
        local.ctx.caller_scope = Some(caller.effective_scope());
        local.ctx.error_span = Some(caller.ctx.error_span.unwrap_or(span));
        local.generics_mut().domains = caller.generics.domains.clone();
        local.generics_mut().assumed_guards = caller.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = caller.generics.pattern_narrowed.clone();
        local.generics_mut().values.clone_from(&supplied);
        for param in &decl.generics {
            let Some(definition) = self.resolve(param.name.span) else {
                continue;
            };
            if let Some(argument) = supplied.get(&definition) {
                self.record_generic_argument(caller, definition, argument, span);
                self.validate_static_checks(&mut local, param, argument, span);
            }
            if let Some(GenericValue::Type(actual)) = supplied.get(&definition) {
                let mut actual = self.normalize(actual);
                if let Ty::Infer(var) = actual
                    && self.infer.never_unified.contains(&var)
                {
                    self.bind_variable(var, &Ty::Never);
                    actual = Ty::Never;
                }
                let diags_before = self.diagnostics.len();
                self.check_domain_bound(caller, &mut local, param, &actual, span);
                if self.diagnostics.len() == diags_before
                    && self.contains_infer(&actual)
                    && !matches!(actual, Ty::Infer(id) if self.is_float_infer(id))
                    && !caller.flags.shadow
                {
                    self.pending_infer_checks.push(
                        crate::check::PendingInferCheck::NominalGeneric {
                            ty: actual,
                            param_name: param.name.value.clone(),
                            span,
                        },
                    );
                }
            }
        }
    }

    pub(crate) fn is_portable_guard_def(&self, def_id: DefinitionId) -> bool {
        if self.hir.intrinsic(def_id) == Some(lang_hir::Intrinsic::MetaIsPortable) {
            return true;
        }
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let ast = self.ast(file);
        let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind else {
            return false;
        };
        let TypeDefinition::Function(params, _, body) = &decl.definition else {
            return false;
        };
        if params.len() != 1 {
            return false;
        }
        self.expr_intrinsic_head(file, *body) == Some(lang_hir::Intrinsic::MetaIsPortable)
    }

    pub(crate) fn is_flat_guard_def(&self, def_id: DefinitionId) -> bool {
        self.is_flat_guard_def_depth(def_id, 0)
    }

    fn is_flat_guard_def_depth(&self, def_id: DefinitionId, depth: usize) -> bool {
        if depth > 4 {
            return false;
        }
        if self.hir.intrinsic(def_id) == Some(lang_hir::Intrinsic::ReflectIsFlat) {
            return true;
        }
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let ast = self.ast(file);
        let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind else {
            return false;
        };
        let TypeDefinition::Function(params, _, body) = &decl.definition else {
            return false;
        };
        if params.len() != 1 {
            return false;
        }
        self.expr_implies_flat(file, *body, depth + 1)
    }

    fn expr_implies_flat(
        &self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
        depth: usize,
    ) -> bool {
        let inner = self.peel_single_expr_block(file, expr);
        match &self.ast(file).expr(inner).value {
            syntax::Expr::Binary { op, left, right } if op.value == "&&" => {
                self.expr_implies_flat(file, *left, depth)
                    || self.expr_implies_flat(file, *right, depth)
            }
            syntax::Expr::Call { callee, .. } => {
                if let syntax::Expr::Path(path) = &self.ast(file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    return self.is_flat_guard_def_depth(id, depth);
                }
                false
            }
            syntax::Expr::Path(path) => self
                .resolve(path.span)
                .is_some_and(|id| self.is_flat_guard_def_depth(id, depth)),
            _ => false,
        }
    }

    fn peel_single_expr_block(
        &self,
        file: lang_source::span::FileId,
        mut expr: syntax::ExprId,
    ) -> syntax::ExprId {
        let ast = self.ast(file);
        while let syntax::Expr::Block {
            statements,
            helpers,
        } = &ast.expr(expr).value
        {
            if helpers.is_empty()
                && let [only] = statements.as_slice()
                && let StmtKind::Expr(inner) = ast.stmt(*only).value.kind
            {
                expr = inner;
            } else {
                break;
            }
        }
        expr
    }

    fn expr_intrinsic_head(
        &self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
    ) -> Option<lang_hir::Intrinsic> {
        let inner = self.peel_single_expr_block(file, expr);
        if let syntax::Expr::Call { callee, .. } = &self.ast(file).expr(inner).value
            && let syntax::Expr::Path(path) = &self.ast(file).expr(*callee).value
            && let Some(id) = self.resolve(path.span)
        {
            return self.hir.intrinsic(id);
        }
        None
    }

    fn extract_finite_guard_types(&mut self, guard_def: DefinitionId) -> Option<Vec<Ty>> {
        let def = self.hir.definition(guard_def);
        let stmt = def.stmt?;
        let file = def.name.span.file;
        let ast = self.ast(file);
        let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind else {
            return None;
        };
        let TypeDefinition::Function(params, _, body) = &decl.definition else {
            return None;
        };
        if params.len() != 1 || super::is_value_generic_param(params.first()?) {
            return None;
        }
        let body = self.peel_single_expr_block(file, *body);
        let syntax::Expr::Match { value, arms, .. } = &ast.expr(body).value else {
            return None;
        };
        if !matches!(
            ast.expr(*value).value,
            syntax::Expr::Quote(syntax::QuoteTarget::Type(_))
        ) {
            return None;
        }
        let mut arm_ty_ids: Vec<syntax::TypeId> = Vec::new();
        for arm in arms {
            let syntax::MatchArm::Case {
                pattern,
                guard: None,
                body: arm_body,
            } = arm
            else {
                return None;
            };
            let arm_expr = self.peel_single_expr_block(file, *arm_body);
            let is_true = matches!(
                &ast.expr(arm_expr).value,
                syntax::Expr::Literal(lit) if lit.kind == syntax::LiteralKind::Bool && lit.text == "true"
            );
            let is_false = matches!(
                &ast.expr(arm_expr).value,
                syntax::Expr::Literal(lit) if lit.kind == syntax::LiteralKind::Bool && lit.text == "false"
            );
            if is_false {
                continue;
            }
            if !is_true {
                return None;
            }
            let mut stack = vec![*pattern];
            while let Some(pat_id) = stack.pop() {
                match &ast.pattern(pat_id).value {
                    syntax::Pattern::Or(items) => stack.extend(items.iter().copied()),
                    syntax::Pattern::Type(ty_id) => arm_ty_ids.push(*ty_id),
                    _ => return None,
                }
            }
        }
        if arm_ty_ids.is_empty() || arm_ty_ids.len() > 16 {
            return None;
        }
        let mut guard_env = Env::new(file, def.scope);
        guard_env.ctx.phase = Phase::TypeEval;
        guard_env.flags.shadow = true;
        guard_env.flags.allow_domain = true;
        let mut out = Vec::new();
        for ty_id in arm_ty_ids {
            if self.is_pattern_only_type(&guard_env, ty_id) {
                return None;
            }
            let ty = self.type_expr(&mut guard_env, ty_id);
            let norm = self.normalize(&ty);
            match norm {
                Ty::Domain(members) => {
                    for m in members {
                        if matches!(m.erased_base(), Ty::Param(_) | Ty::Infer(_) | Ty::Unknown) {
                            return None;
                        }
                        if !out.contains(&m) {
                            out.push(m);
                        }
                    }
                }
                other => {
                    if matches!(
                        other.erased_base(),
                        Ty::Param(_) | Ty::Infer(_) | Ty::Unknown
                    ) {
                        return None;
                    }
                    if !out.contains(&other) {
                        out.push(other);
                    }
                }
            }
        }
        (!out.is_empty() && out.len() <= 16).then_some(out)
    }

    fn probe_concrete_satisfies_guard(
        &mut self,
        env: &mut Env,
        check: &syntax::Path,
        ty: &Ty,
        span: Span,
    ) -> bool {
        let before = self.diagnostics.len();
        let prev_shadow = env.flags.shadow;
        env.flags.shadow = false;
        self.apply_static_check(env, check, &GenericValue::Type(ty.clone()), span);
        env.flags.shadow = prev_shadow;
        let ok = self.diagnostics.len() == before;
        self.diagnostics.truncate(before);
        ok
    }

    fn guard_expr_implies(
        &self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
        target_id: DefinitionId,
        target_intrinsic: Option<lang_hir::Intrinsic>,
    ) -> bool {
        let inner = self.peel_single_expr_block(file, expr);
        match &self.ast(file).expr(inner).value {
            syntax::Expr::Binary { op, left, right } if op.value == "&&" => {
                self.guard_expr_implies(file, *left, target_id, target_intrinsic)
                    || self.guard_expr_implies(file, *right, target_id, target_intrinsic)
            }
            syntax::Expr::Path(path) => self.resolve(path.span) == Some(target_id),
            syntax::Expr::Call { callee, .. } => {
                if let syntax::Expr::Path(path) = &self.ast(file).expr(*callee).value
                    && let Some(cid) = self.resolve(path.span)
                {
                    return cid == target_id
                        || (target_intrinsic.is_some()
                            && self.hir.intrinsic(cid) == target_intrinsic);
                }
                false
            }
            _ => false,
        }
    }

    fn guard_implies(
        &mut self,
        env: &mut Env,
        assumed_id: DefinitionId,
        target_id: DefinitionId,
        target_path: &syntax::Path,
        span: Span,
    ) -> bool {
        if assumed_id == target_id {
            return true;
        }
        let target_def = self.hir.definition(target_id);
        let target_intrinsic = target_def.stmt.and_then(|stmt| {
            let tf = target_def.name.span.file;
            let StmtKind::Type(td) = &self.ast(tf).stmt(stmt).value.kind else {
                return None;
            };
            let TypeDefinition::Function(tp, _, tb) = &td.definition else {
                return None;
            };
            (tp.len() == 1)
                .then(|| self.expr_intrinsic_head(tf, *tb))
                .flatten()
        });
        if target_intrinsic.is_some() && self.hir.intrinsic(assumed_id) == target_intrinsic {
            return true;
        }
        // 1. Finite type-pattern match witnesses (e.g., IntTarget -> Target, Mmio::Target -> Meta::Flat).
        if let Some(witnesses) = self.extract_finite_guard_types(assumed_id) {
            return witnesses
                .iter()
                .all(|w| self.probe_concrete_satisfies_guard(env, target_path, w, span));
        }
        let assumed_def = self.hir.definition(assumed_id);
        let Some(assumed_stmt) = assumed_def.stmt else {
            return false;
        };
        let assumed_file = assumed_def.name.span.file;
        let StmtKind::Type(assumed_decl) = &self.ast(assumed_file).stmt(assumed_stmt).value.kind
        else {
            return false;
        };
        let TypeDefinition::Function(assumed_params, _, assumed_body) = &assumed_decl.definition
        else {
            return false;
        };
        if assumed_params.len() != 1 {
            return false;
        }
        // 2. Conjunction implication (e.g., FlatRecord = Record<T> && is_flat(<T>)).
        if self.guard_expr_implies(assumed_file, *assumed_body, target_id, target_intrinsic) {
            return true;
        }
        // 3. Structural nominal-record -> record and non-empty-tuple -> tuple inclusion.
        let assumed_inner = self.peel_single_expr_block(assumed_file, *assumed_body);
        if let syntax::Expr::Match { arms, .. } = &self.ast(assumed_file).expr(assumed_inner).value
            && let Some(syntax::MatchArm::Case {
                pattern: first_pat,
                guard: None,
                ..
            }) = arms.first()
            && let syntax::Pattern::Type(pat_ty_id) =
                &self.ast(assumed_file).pattern(*first_pat).value
            && let Some(target_stmt) = target_def.stmt
        {
            let target_file = target_def.name.span.file;
            if let StmtKind::Type(target_decl) = &self.ast(target_file).stmt(target_stmt).value.kind
                && let TypeDefinition::Function(target_params, _, target_body) =
                    &target_decl.definition
                && target_params.len() == 1
            {
                let target_inner = self.peel_single_expr_block(target_file, *target_body);
                if let syntax::Expr::Match {
                    arms: target_arms, ..
                } = &self.ast(target_file).expr(target_inner).value
                {
                    let is_nom_rec = matches!(
                        &self.ast(assumed_file).ty(*pat_ty_id).value,
                        Type::NominalPattern { payload, .. }
                            if matches!(
                                &self.ast(assumed_file).ty(*payload).value,
                                Type::Record { fields, tail: Some(syntax::FieldTail::Open) } if fields.is_empty()
                            )
                    );
                    if is_nom_rec && target_arms.len() >= 2 {
                        let has_open_rec = matches!(
                            target_arms.first(),
                            Some(syntax::MatchArm::Case { pattern, .. })
                                if matches!(
                                    &self.ast(target_file).pattern(*pattern).value,
                                    syntax::Pattern::Type(tid)
                                        if matches!(
                                            &self.ast(target_file).ty(*tid).value,
                                            Type::Record { fields, tail: Some(syntax::FieldTail::Open) } if fields.is_empty()
                                        )
                                )
                        );
                        let has_nom_unwrap = matches!(
                            target_arms.get(1),
                            Some(syntax::MatchArm::Case { pattern, .. })
                                if matches!(
                                    &self.ast(target_file).pattern(*pattern).value,
                                    syntax::Pattern::Type(tid)
                                        if matches!(&self.ast(target_file).ty(*tid).value, Type::NominalPattern { .. })
                                )
                        );
                        if has_open_rec && has_nom_unwrap {
                            return true;
                        }
                    }
                    let is_nonempty_tuple =
                        matches!(&self.ast(assumed_file).ty(*pat_ty_id).value, Type::TupleAny);
                    if is_nonempty_tuple
                        && let Some(syntax::MatchArm::Case { pattern, .. }) = target_arms.first()
                    {
                        let mut stack = vec![*pattern];
                        while let Some(pid) = stack.pop() {
                            match &self.ast(target_file).pattern(pid).value {
                                syntax::Pattern::Or(items) => stack.extend(items.iter().copied()),
                                syntax::Pattern::Type(tid)
                                    if matches!(
                                        &self.ast(target_file).ty(*tid).value,
                                        Type::TupleAny
                                    ) =>
                                {
                                    return true;
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        false
    }

    fn param_satisfies_guard(
        &mut self,
        env: &mut Env,
        param_id: DefinitionId,
        check: &syntax::Path,
        guard_def: Option<DefinitionId>,
        span: Span,
    ) -> bool {
        if env.generics.pattern_narrowed.contains(&param_id) {
            return true;
        }
        let is_unary = check
            .segments
            .last()
            .is_some_and(|seg| seg.arguments.is_empty());
        if is_unary
            && let Some(gdef) = guard_def
            && let Some(assumed) = env.generics.assumed_guards.get(&param_id).cloned()
        {
            if assumed.contains(&gdef) {
                return true;
            }
            for assumed_id in assumed {
                if self.guard_implies(env, assumed_id, gdef, check, span) {
                    return true;
                }
            }
        }
        if let Some(domain) = env.generics.domains.get(&param_id).cloned()
            && !domain.is_empty()
            && domain.len() <= 16
            && domain
                .iter()
                .all(|m| !matches!(m.erased_base(), Ty::Param(_) | Ty::Infer(_) | Ty::Unknown))
        {
            return domain
                .iter()
                .all(|m| self.probe_concrete_satisfies_guard(env, check, m, span));
        }
        false
    }

    fn validate_single_static_check(
        &mut self,
        env: &mut Env,
        check: &syntax::Path,
        value: &GenericValue,
        span: Span,
        owner_file: lang_source::span::FileId,
        owner_scope: lang_hir::ScopeId,
    ) {
        if env.flags.shadow {
            return;
        }
        if let GenericValue::Type(ty) = value {
            match ty.erased_base() {
                Ty::Infer(_) | Ty::Unknown => return,
                Ty::Param(param_id) => {
                    let guard_def = self.resolve(check.span);
                    let mut check_env = env.clone();
                    check_env.ctx.file = owner_file;
                    check_env.ctx.scope = owner_scope;
                    if !self.param_satisfies_guard(&mut check_env, param_id, check, guard_def, span)
                    {
                        self.error(
                            Code::E0301,
                            env.ctx.error_span.unwrap_or(span),
                            format!(
                                "type parameter {} does not satisfy static check '{}'",
                                self.hir.definition(param_id).name.value,
                                crate::check::path_name(check),
                            ),
                        );
                    }
                    return;
                }
                _ => {}
            }
        }
        let mut check_env = env.clone();
        check_env.ctx.file = owner_file;
        check_env.ctx.scope = owner_scope;
        self.apply_static_check(&mut check_env, check, value, span);
    }

    pub(crate) fn validate_static_checks(
        &mut self,
        env: &mut Env,
        parameter: &GenericParam,
        value: &GenericValue,
        span: Span,
    ) {
        let value = match value {
            GenericValue::Type(ty) => GenericValue::Type(self.normalize(ty)),
            value => value.clone(),
        };
        if env.flags.shadow
            || matches!(
                &value,
                GenericValue::Type(ty)
                    if matches!(ty.erased_base(), Ty::Infer(_) | Ty::Unknown)
            )
        {
            return;
        }
        let owner_file = parameter.name.span.file;
        let owner_scope = env.ctx.scope;
        if let GenericValue::Data(data) = &value
            && super::is_value_generic_param(parameter)
            && !matches!(data, Value::Unit)
            && let Some(expected) = self
                .resolve(parameter.name.span)
                .and_then(|id| self.bindings.get(&id))
                .cloned()
        {
            // Literals, constant paths and blocks obey the same scalar
            // domain. The static evaluator does not coerce values.
            let actual = Ty::literal_base(data);
            if !matches!(actual, Ty::Unknown)
                && !matches!(
                    expected.base_ty(),
                    Ty::Unknown | Ty::Param(_) | Ty::TypeFn { .. }
                )
                && !self.fits(env, &Ty::Literal(data.clone()), expected.base_ty())
            {
                self.error(
                    Code::E0323,
                    span,
                    format!(
                        "static argument '{}' requires '{}', found '{}'",
                        parameter.name.value,
                        expected.display(self.hir),
                        actual.display(self.hir)
                    ),
                );
            }
            self.check_static_int_domain(&expected, data, span);
        }
        let param_guards: Vec<syntax::Path> = self
            .ast(owner_file)
            .generic_param_named_guards(parameter)
            .into_iter()
            .cloned()
            .collect();
        let has_explicit_base = parameter.bound.iter().any(|&b| {
            !matches!(
                self.ast(owner_file).ty(b).value,
                syntax::Type::Refined(None, _)
            )
        });
        let skip = if has_explicit_base && matches!(value, GenericValue::Data(_)) {
            self.count_leading_type_pipe_guards(&param_guards)
        } else {
            0
        };
        for check in param_guards.get(skip..).unwrap_or(&[]) {
            self.validate_single_static_check(env, check, &value, span, owner_file, owner_scope);
        }
    }

    pub(crate) fn prepare_meta_call(
        &mut self,
        caller: &Env,
        target: DefinitionId,
        generics: &HashMap<DefinitionId, GenericValue>,
        application: &crate::staging::Application<'_>,
    ) -> Option<crate::staging::MetaSpecialization> {
        let def = self.hir.definition(target);
        let stmt = def.stmt?;
        let StmtKind::Function(function) = &self.ast(def.name.span.file).stmt(stmt).value.kind
        else {
            return None;
        };
        let mut local = Env::new(def.name.span.file, def.scope);
        local.generics_mut().values = generics
            .iter()
            .map(|(&id, arg)| {
                let arg = match arg {
                    GenericValue::Type(ty) => GenericValue::Type(self.normalize(ty)),
                    value => value.clone(),
                };
                (id, arg)
            })
            .collect();
        Some(self.prepare_meta_parameters(
            caller,
            local,
            def.name.span,
            &function.signature.params,
            function.is_meta,
            application,
        ))
    }

    pub(crate) fn prepare_meta_parameters(
        &mut self,
        caller: &Env,
        mut local: Env,
        target: Span,
        parameters: &[syntax::Parameter],
        is_meta_fn: bool,
        application: &crate::staging::Application<'_>,
    ) -> crate::staging::MetaSpecialization {
        use crate::staging::{MetaCall, StaticBinding, StaticInput};
        let span = application.span;
        local.ctx.phase = Phase::TypeEval;
        let callee = local.clone();
        let mut bindings = self
            .proof_scratch
            .generic_inputs
            .remove(&span)
            .unwrap_or_default();
        let mut aliases = BTreeMap::new();
        for (index, parameter) in parameters
            .iter()
            .enumerate()
            .filter(|(_, p)| p.is_meta || is_meta_fn)
        {
            let input = application.inputs.get(&index).cloned().or_else(|| {
                if application.supplied.get(index) != Some(&true)
                    && let Some(default) = parameter.default
                {
                    if parameter.is_meta {
                        self.stage_static_argument(&local, default, false)
                    } else {
                        self.stage_static_argument_optional(&local, default, false)
                    }
                } else {
                    None
                }
            });
            let Some(input) = input else { continue };
            let name = parameter
                .name
                .as_ref()
                .and_then(|name| self.resolve(name.span));
            if let StaticInput::Ready(value) = &input {
                if let Some(id) = name {
                    local
                        .generics_mut()
                        .values
                        .insert(id, GenericValue::Data(value.clone()));
                }
            } else if let StaticInput::Supplied(expr) = &input
                && let Some(id) = name
                && let syntax::Expr::Path(path) = &self.ast(caller.ctx.file).expr(*expr).value
                && let Some(source) = self.resolve(path.span)
                && self.staging.meta_parameters.contains(&source)
            {
                aliases.insert(id, source);
            }
            let param_guards: Vec<syntax::Path> = self
                .ast(local.ctx.file)
                .refined_named_guards_opt(parameter.ty)
                .into_iter()
                .cloned()
                .collect();
            bindings.push(StaticBinding {
                domain: parameter
                    .ty
                    .and_then(|ty| self.types.get(&self.ast(local.ctx.file).ty(ty).span))
                    .and_then(Ty::static_integer_domain),
                name,
                guards: param_guards,
                input,
            });
        }
        let uses_deferred_inputs = bindings
            .iter()
            .any(|binding| !matches!(binding.input, StaticInput::Ready(_)));
        let abstract_types = local.generics.values.values().any(
            |value| matches!(value, GenericValue::Type(ty) if ty.has_unresolved_static_type()),
        );
        let needs_specialization = uses_deferred_inputs
            || abstract_types && bindings.iter().any(|binding| !binding.guards.is_empty());
        if !needs_specialization {
            for binding in &bindings {
                if let StaticInput::Ready(value) = &binding.input {
                    if let Some(ty) = &binding.domain {
                        self.check_static_int_domain(ty, value, span);
                    }
                    self.check_meta_input(&mut local, &binding.guards, value, span);
                }
            }
        }
        if caller.ctx.phase == Phase::Runtime {
            self.staging.meta_calls.insert(
                span,
                MetaCall {
                    caller: crate::env::StagingEnv::from_env(caller),
                    callee: crate::env::StagingEnv::from_env(&callee),
                    bindings,
                    target,
                    needs_specialization,
                },
            );
        }
        crate::staging::MetaSpecialization {
            env: local,
            aliases,
        }
    }

    pub(crate) fn specialize_meta_result(
        &mut self,
        context: crate::staging::MetaSpecialization,
        result: &Ty,
        span: Span,
    ) -> Ty {
        let crate::staging::MetaSpecialization {
            env: mut local,
            aliases,
        } = context;
        let mut result = self.specialize_projections(&mut local, &self.normalize(result), span);
        if result.has_computed_type() {
            result = self.reduce_computed_types(&result, &local.generics.values, &aliases, span);
        }
        crate::check::transform(&result, &mut |ty| match ty {
            Ty::Projection(base, key) => aliases
                .get(key)
                .map(|&source| Ty::Projection(base.clone(), source)),
            _ => None,
        })
    }

    pub(crate) fn apply_static_check(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        input: &GenericValue,
        span: Span,
    ) {
        let Some(check) = self.resolve(path.span) else {
            return;
        };
        self.apply_resolved_static_check(env, check, path, input, span);
    }

    pub(crate) fn apply_resolved_static_check(
        &mut self,
        env: &mut Env,
        check: DefinitionId,
        path: &syntax::Path,
        input: &GenericValue,
        span: Span,
    ) {
        let def = self.hir.definition(check);
        if matches!(def.kind, DefinitionKind::Primitive(_)) {
            return;
        }
        let Some(stmt) = def.stmt else { return };
        let file = def.name.span.file;
        let StmtKind::Type(declaration) = &self.ast(file).stmt(stmt).value.kind else {
            self.error(
                Code::E0365,
                path.span,
                "static check requires a type function",
            );
            return;
        };
        if let TypeDefinition::Data(ty_id) = &declaration.definition
            && declaration.kind == syntax::TypeKind::Alias
            && let Type::Range {
                start,
                end,
                inclusive,
            } = &self.ast(file).ty(*ty_id).value
        {
            let call_span = env.ctx.error_span.unwrap_or(span);
            if let GenericValue::Data(Value::Int(val)) = input {
                let eval_bound = |e: syntax::ExprId| -> Option<num_bigint::BigInt> {
                    match &self.ast(file).expr(e).value {
                        syntax::Expr::Literal(lit) => match super::super::literal(lit).ok()? {
                            Value::Int(n) => Some(n),
                            _ => None,
                        },
                        syntax::Expr::Unary { op, value } if op.value == "-" => {
                            if let syntax::Expr::Literal(lit) = &self.ast(file).expr(*value).value
                                && let Ok(Value::Int(n)) = super::super::literal(lit)
                            {
                                Some(-n)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                };
                let lo_ok = start.and_then(eval_bound).is_none_or(|lo| val >= &lo);
                let hi_ok = end
                    .and_then(eval_bound)
                    .is_none_or(|hi| if *inclusive { val <= &hi } else { val < &hi });
                if !(lo_ok && hi_ok) {
                    self.error(
                        Code::E0364,
                        call_span,
                        format!(
                            "static value {} does not satisfy range check '{}'",
                            val, declaration.name.value
                        ),
                    );
                }
            } else {
                self.error(
                    Code::E0365,
                    call_span,
                    "range static check requires an integer value",
                );
            }
            return;
        }
        if let TypeDefinition::Data(ty_id) = &declaration.definition
            && declaration.kind == syntax::TypeKind::Alias
            && let Type::Refined(_, preds) = self.ast(file).ty(*ty_id).value.clone()
        {
            let generics = declaration.generics.clone();
            let arguments = path
                .segments
                .last()
                .map_or(&[][..], |segment| segment.arguments.as_slice());
            let mut local = Env::new(file, def.scope);
            local.ctx.phase = Phase::TypeEval;
            local.ctx.caller_scope = Some(env.effective_scope());
            local.ctx.error_span = env.ctx.error_span.or(Some(span));
            local.generics_mut().domains = env.generics.domains.clone();
            local.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
            local.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();
            for (idx, param) in generics.iter().enumerate() {
                if let Some(pid) = self.resolve(param.name.span)
                    && let Some(arg) = arguments.get(idx)
                {
                    let val = self.generic_argument(env, param, arg, span);
                    local.generics_mut().values.insert(pid, val);
                }
            }
            for pred in &preds {
                if let syntax::RefinementPred::Named(inner_path) = pred {
                    self.apply_static_check(&mut local, inner_path, input, span);
                }
            }
            return;
        }
        let TypeDefinition::Function(parameters, _, body) = &declaration.definition else {
            self.error(
                Code::E0365,
                path.span,
                "static check requires a type function",
            );
            return;
        };
        let parameters = parameters.clone();
        let body = *body;
        let arguments = path
            .segments
            .last()
            .map_or(&[][..], |segment| segment.arguments.as_slice());
        let call_span = env.ctx.error_span.unwrap_or(span);
        let mut local = Env::new(file, def.scope);
        local.ctx.phase = Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(call_span);
        local.generics_mut().domains = env.generics.domains.clone();
        local.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();

        if matches!(input, GenericValue::Data(_)) {
            let (type_params, Some(subject), trailing) =
                super::partition_type_fn_params(&parameters)
            else {
                self.error(
                    Code::E0340,
                    path.span,
                    "static check requires an input parameter",
                );
                return;
            };
            if let Some(id) = self.resolve(subject.name.span) {
                local.generics_mut().values.insert(id, input.clone());
                if let GenericValue::Data(val) = input {
                    let actual_ty = self.value_static_ty(env, val);
                    if actual_ty != Ty::Unknown {
                        local.generics_mut().value_param_tys.insert(id, actual_ty);
                    }
                }
            }
            let mut value_bindings: Vec<(&GenericParam, GenericValue)> =
                vec![(subject, input.clone())];
            if !type_params.is_empty() {
                if arguments.len() > trailing.len() + type_params.len() {
                    self.error(Code::E0340, path.span, "too many static check arguments");
                    return;
                }
                let val_args = arguments.get(..trailing.len()).unwrap_or(arguments);
                let type_args = arguments.get(trailing.len()..).unwrap_or_default();
                for (index, tp) in type_params.iter().enumerate() {
                    if let Some(id) = self.resolve(tp.name.span) {
                        let val = if let Some(arg) = type_args.get(index) {
                            self.generic_argument(env, tp, arg, span)
                        } else {
                            GenericValue::Type(self.fresh())
                        };
                        local.generics_mut().values.insert(id, val);
                    }
                }
                for (index, parameter) in trailing.iter().enumerate() {
                    let value = if let Some(argument) = val_args.get(index) {
                        self.generic_argument(env, parameter, argument, span)
                    } else if let Some(default) = &parameter.default {
                        self.generic_argument(&mut local, parameter, default, span)
                    } else {
                        self.error(Code::E0340, path.span, "missing static check argument");
                        return;
                    };
                    if let Some(id) = self.resolve(parameter.name.span) {
                        local.generics_mut().values.insert(id, value.clone());
                        if let GenericValue::Data(val) = &value {
                            let actual_ty = self.value_static_ty(env, val);
                            if actual_ty != Ty::Unknown {
                                local.generics_mut().value_param_tys.insert(id, actual_ty);
                            }
                        }
                    }
                    value_bindings.push((parameter, value));
                }
            } else {
                if arguments.len() > trailing.len() {
                    self.error(Code::E0340, path.span, "too many static check arguments");
                    return;
                }
                for (index, parameter) in trailing.iter().enumerate() {
                    let value = if let Some(argument) = arguments.get(index) {
                        self.generic_argument(env, parameter, argument, span)
                    } else if let Some(default) = &parameter.default {
                        self.generic_argument(&mut local, parameter, default, span)
                    } else {
                        self.error(Code::E0340, path.span, "missing static check argument");
                        return;
                    };
                    if let Some(id) = self.resolve(parameter.name.span) {
                        local.generics_mut().values.insert(id, value.clone());
                        if let GenericValue::Data(val) = &value {
                            let actual_ty = self.value_static_ty(env, val);
                            if actual_ty != Ty::Unknown {
                                local.generics_mut().value_param_tys.insert(id, actual_ty);
                            }
                        }
                    }
                    value_bindings.push((parameter, value));
                }
            }
            for (param, val) in value_bindings {
                self.validate_static_checks(&mut local, param, &val, span);
            }
        } else {
            let Some((first, parameters)) = parameters.split_first() else {
                self.error(
                    Code::E0340,
                    path.span,
                    "static check requires an input parameter",
                );
                return;
            };
            if arguments.len() > parameters.len() {
                self.error(Code::E0340, path.span, "too many static check arguments");
                return;
            }
            if let Some(id) = self.resolve(first.name.span) {
                local.generics_mut().values.insert(id, input.clone());
            }
            let mut trailing_bindings = Vec::new();
            for (index, parameter) in parameters.iter().enumerate() {
                let value = if let Some(argument) = arguments.get(index) {
                    self.generic_argument(env, parameter, argument, span)
                } else if let Some(default) = &parameter.default {
                    self.generic_argument(&mut local, parameter, default, span)
                } else {
                    self.error(Code::E0340, path.span, "missing static check argument");
                    return;
                };
                if let Some(id) = self.resolve(parameter.name.span) {
                    local.generics_mut().values.insert(id, value.clone());
                }
                trailing_bindings.push((parameter, value));
            }
            for (param, val) in trailing_bindings {
                self.validate_static_checks(&mut local, param, &val, span);
            }
        }
        self.finish_static_check(check, &local, body, input, span, call_span);
    }

    fn finish_static_check(
        &mut self,
        check: DefinitionId,
        local: &Env,
        body: syntax::ExprId,
        input: &GenericValue,
        span: Span,
        call_span: Span,
    ) {
        if self.type_stack_exceeded() {
            self.error(
                Code::E0811,
                span,
                "static checks exceeded the evaluation budget",
            );
            return;
        }
        let has_unresolved = local.generics.values.values().any(|v| {
            matches!(
                v,
                GenericValue::Type(ty) if matches!(ty, Ty::Unknown) || ty.has_unresolved_static_type()
            )
        });
        self.guards.stack.push(check);
        let prev_sealed = std::mem::replace(&mut self.sealed_type_match_hit, false);
        let raw_eval = if local.flags.shadow {
            None
        } else {
            Some(self.evaluate_static(local, body))
        };
        let hit_sealed = std::mem::replace(&mut self.sealed_type_match_hit, prev_sealed);
        let result = match raw_eval {
            None => None,
            Some(Err(crate::eval::Signal::Dependent(_))) if has_unresolved => None,
            Some(Err(crate::eval::Signal::CompileError { .. })) if hit_sealed => {
                self.error(Code::E0308, call_span, "type representation is sealed");
                None
            }
            Some(other) => self.finish_eval_unrecorded(call_span, other, true),
        };
        self.guards.stack.pop();
        let Some(result) = result else { return };
        match (input, result) {
            (GenericValue::Type(actual), Value::Type(ty)) if *actual == *ty && *ty != Ty::Never => {
            }
            (GenericValue::Type(_), Value::Bool(true)) => {}
            (GenericValue::Type(actual), Value::Type(_) | Value::Bool(false)) => {
                if hit_sealed {
                    self.error(Code::E0308, span, "type representation is sealed");
                } else {
                    let check_name = &self.hir.definition(check).name.value;
                    let note = format!(
                        "type `{}` does not satisfy static check `{check_name}`",
                        actual.display(self.hir)
                    );
                    self.error_diag(
                        lang_source::diag::Diagnostic::error(
                            Code::E0301,
                            span,
                            "type rejected by static check",
                        )
                        .with_note(note),
                    );
                }
            }
            (GenericValue::Type(_), _) => {
                self.error(
                    Code::E0365,
                    span,
                    "static type check must return a type value or bool",
                );
            }
            (_, Value::Bool(true)) => {}
            (_, Value::Bool(false)) => {
                self.error(Code::E0364, span, "value rejected by static check");
            }
            _ => self.error(Code::E0365, span, "static value check must return `bool`"),
        }
    }

    /// A static argument can depend on an enclosing specialization. Its
    /// expression is checked now and materialized with the other static
    /// inputs of this application, before entering the callee.
    fn defer_value_argument(
        &mut self,
        env: &Env,
        param: &GenericParam,
        id: DefinitionId,
        expr: syntax::ExprId,
        site: Span,
    ) -> bool {
        let span = self.ast(env.ctx.file).expr(expr).span;
        if !self.hir.references_within(span).any(|(_, source)| {
            self.staging.meta_parameters.contains(&source)
                && !matches!(
                    env.generics.values.get(&source),
                    Some(GenericValue::Data(_))
                )
        }) {
            return false;
        }
        let mut formal = Env::new(param.name.span.file, self.hir.definition(id).scope);
        formal.ctx.phase = Phase::TypeEval;
        formal.generics = env.generics.clone();
        let expected = self
            .value_generic_param_type(&mut formal, param)
            .unwrap_or(Ty::Unknown);
        let mut checked = self.static_block_env(env, &expected);
        checked.flags.static_boundary = Some(span);
        self.expect(&mut checked, expr, &expected);
        if env.flags.shadow {
            return true;
        }
        let Some(input) = self.stage_static_argument(&checked, expr, true) else {
            return true;
        };
        let guards = self
            .ast(param.name.span.file)
            .generic_param_named_guards(param)
            .into_iter()
            .cloned()
            .collect();
        self.proof_scratch
            .generic_inputs
            .entry(site)
            .or_default()
            .push(crate::staging::StaticBinding {
                name: Some(id),
                input,
                guards,
                domain: expected.static_integer_domain(),
            });
        true
    }

    pub(crate) fn call_argument_types(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        args: &[GenericArg],
        span: Span,
    ) -> HashMap<DefinitionId, GenericValue> {
        let def = self.hir.definition(id);
        let mut generics = HashMap::new();
        if let Some(stmt) = def.stmt
            && let StmtKind::Function(fun) = &self.ast(def.name.span.file).stmt(stmt).value.kind
        {
            if let Some(extra) = args.get(fun.generics.len()) {
                let ast = self.ast(env.ctx.file);
                let position = match extra {
                    GenericArg::Type(ty) => ast.ty(*ty).span,
                    GenericArg::Value(value) => ast.expr(*value).span,
                    GenericArg::Effect(_, span) => *span,
                    GenericArg::Mode(storage) => storage.keyword_span.unwrap_or(span),
                };
                self.error(Code::E0340, position, "too many generic arguments");
            }
            for (index, param) in fun.generics.iter().enumerate() {
                if let Some(id) = self.resolve(param.name.span) {
                    if super::is_value_generic_param(param) && !param.is_effect {
                        let Some(arg) = args.get(index) else {
                            self.error(
                                Code::E0344,
                                span,
                                format!("supply the static value argument '{}'", param.name.value),
                            );
                            continue;
                        };
                        if let GenericArg::Value(expr) = arg
                            && env.ctx.phase == Phase::Runtime
                            && self.defer_value_argument(env, param, id, *expr, span)
                        {
                            continue;
                        }
                    }
                    let argument = match args.get(index) {
                        Some(arg) => self.generic_argument(env, param, arg, span),
                        None if param.is_effect => {
                            GenericValue::Effects(crate::EffectRow::infer(self.fresh_effect()))
                        }
                        None => {
                            let ty = self.fresh();
                            if self.arithmetic_parameters.contains(&id)
                                && let Ty::Infer(var) = ty
                            {
                                self.infer.arithmetic_infers.insert(var);
                            }
                            GenericValue::Type(ty)
                        }
                    };
                    generics.insert(id, argument);
                }
            }
        }
        generics
    }
}
