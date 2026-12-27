use std::{
    collections::{BTreeMap, HashMap},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, GenericArg, GenericParam, StmtKind, Type, TypeDefinition};

use crate::{
    Adt, AdtKind, Callable, GenericValue, Ty, Value,
    check::{Checker, Env, Phase},
    value::static_argument,
};

impl Checker<'_> {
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
        if args.len() > params.len() {
            self.error(Code::E0340, span, "too many generic arguments");
        }
        let is_type_fn = def.stmt.is_some_and(|stmt| {
            matches!(
                &self.ast(def.name.span.file).stmt(stmt).value.kind,
                StmtKind::Type(decl) if matches!(decl.definition, TypeDefinition::Function(_, _))
            )
        });
        let prev_domain = env.flags.allow_domain;
        let prev_phase = env.ctx.phase;
        let prev_sym = env.flags.allow_symbolic_type_arg;
        if is_type_fn {
            env.ctx.phase = Phase::TypeEval;
            env.flags.allow_symbolic_type_arg = true;
        } else {
            env.flags.allow_domain = false;
        }
        let mut values = Vec::new();
        for (index, param) in params.iter().enumerate() {
            let mut is_symbolic = false;
            let value = if let Some(arg) = args.get(index) {
                if is_type_fn && let Some(sym) = self.try_symbolic_value_argument(env, param, arg) {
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
                if let Some(param_id) = self.resolve(param.name.span) {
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
        (values, local)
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
                Type::Named(path)
                    if path.segments.last().is_some_and(|seg| {
                        matches!(seg.name.value.as_str(), "Type" | "Slot" | "Access")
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
                    "effect row parameter requires '@Eff' or '@()' syntax",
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
                                _ => "Immut",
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
                    let mut meta_env = env.clone();
                    meta_env.ctx.phase = Phase::MetaValue;
                    self.eval_root(&meta_env, *expr, true)
                }
                GenericArg::Type(ty) => {
                    let expects_type_value = param.bound.first().is_some_and(|&bound| {
                        matches!(&self.ast(param.name.span.file).ty(bound).value,
                            Type::Named(path) if path.segments.last().is_some_and(|seg| seg.name.value == "Type"))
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
                if let Some(base_ty) = self.value_expr_to_type_argument(env, *base) {
                    return Some(self.project(env, &member, &base_ty, span, true));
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
            for (param, arg) in decl.generics.iter().zip(&adt.arguments) {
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

    pub(crate) fn is_value_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        let unwrapped = self.unwrap_wrapper(env, ty);
        if unwrapped.is_primitive_value() {
            return true;
        }
        if let Ty::Adt(adt) = unwrapped.erased_base() {
            if adt.kind == AdtKind::Sum {
                return !adt.is_linear
                    && crate::program::is_pure_tag_sum_def(
                        self.hir,
                        &self.imported.type_meta,
                        adt.definition,
                    );
            }
            if adt.kind == AdtKind::Nominal
                && !self.hir.unit_constructor(adt.definition)
                && self.representation(env, &adt).is_none()
                && let Some(meta) = self.imported.type_meta.get(&adt.definition)
            {
                return match meta.shared_object {
                    Some(crate::SharedObjectKind::Value) => true,
                    Some(crate::SharedObjectKind::Shared) => false,
                    Some(crate::SharedObjectKind::Param(idx)) => match adt.arguments.get(idx) {
                        Some(GenericValue::Type(arg)) => {
                            let arg = arg.clone();
                            self.is_value_ty(env, &arg)
                        }
                        _ => false,
                    },
                    None => false,
                };
            }
        }
        false
    }

    pub(crate) fn is_let_type_ty(&mut self, env: &Env, ty: &Ty) -> bool {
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
            if adt.is_let {
                return true;
            }
            match adt.kind {
                AdtKind::Sum => {
                    return self
                        .imported
                        .type_meta
                        .get(&adt.definition)
                        .is_some_and(|meta| meta.is_let_type);
                }
                AdtKind::Nominal => {
                    if self.hir.unit_constructor(adt.definition) {
                        return false;
                    }
                    let def = self.hir.definition(adt.definition);
                    if let Some(stmt) = def.stmt
                        && let StmtKind::Type(decl) =
                            &self.ast(def.name.span.file).stmt(stmt).value.kind
                    {
                        if decl.is_let {
                            return true;
                        }
                        match &decl.definition {
                            TypeDefinition::Data(ty_id) => {
                                let ast = self.ast(def.name.span.file);
                                let peeled = lang_hir::Program::peel_refined_ty(ast, *ty_id);
                                if !matches!(ast.ty(peeled).value, Type::Named(_)) {
                                    return false;
                                }
                            }
                            TypeDefinition::Unit | TypeDefinition::Sum(_) => return false,
                            TypeDefinition::Sealed
                            | TypeDefinition::Function(..)
                            | TypeDefinition::BuiltinFunction(..) => {}
                        }
                    }
                    if active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !crate::nested_type_argument(outer, adt))
                    {
                        return false;
                    }
                    active.push(Arc::clone(adt));
                    if let Some(rep) = self.representation(env, adt) {
                        cur = self.normalize(&rep);
                    } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                        if meta.is_let_type {
                            return true;
                        }
                        if let Some(idx) = meta.let_type_param {
                            return match adt.arguments.get(idx) {
                                Some(GenericValue::Type(arg)) => {
                                    let arg = arg.clone();
                                    self.is_let_type_ty(env, &arg)
                                }
                                _ => false,
                            };
                        }
                        return false;
                    } else {
                        return false;
                    }
                }
            }
        }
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

    pub(crate) fn is_value_only_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        if self.is_value_ty(env, ty) {
            return true;
        }
        let unwrapped = self.unwrap_wrapper(env, ty);
        if let Ty::Param(id) = unwrapped
            && let Some(dom) = env.generics.domains.get(&id).cloned()
        {
            return !dom.is_empty() && dom.iter().all(|t| self.is_value_ty(env, t));
        }
        false
    }

    pub(crate) fn parameter_callable_mode(
        &mut self,
        env: &Env,
        param: &crate::Parameter,
    ) -> lang_syntax::syntax::Mode {
        let is_value = self.is_value_ty(env, &param.ty)
            && !(self.is_linear_root_ty(env, &param.ty) && !self.is_no_borrow_ty(env, &param.ty));
        param.callable_mode_with(is_value)
    }

    pub(crate) fn representation(&mut self, _env: &Env, adt: &Adt) -> Option<Ty> {
        let is_dependent =
            !adt.arguments.is_empty() && self.adts.dependent_adts.contains(&adt.definition);
        if is_dependent {
            let norm_args = self.finalize_generic_values(&adt.arguments);
            if let Some(entries) = self.adts.instantiated_nominal_layouts.get(&adt.definition)
                && let Some((_, cached)) = entries.iter().find(|(args, _)| *args == norm_args)
            {
                let rep = cached.clone();
                return (rep != Ty::Adt(Arc::new(adt.clone()))).then_some(rep);
            }
        } else if let Some(layout) = self.adts.nominal_layouts.get(&adt.definition) {
            if adt.arguments.is_empty() {
                let rep = layout.clone();
                return (rep != Ty::Adt(Arc::new(adt.clone()))).then_some(rep);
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
                let rep = crate::check::substitute(layout, &args);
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
            TypeDefinition::Unit => Some(Ty::Unit),
            TypeDefinition::Sealed => None,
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
        local.generics_mut().values.clone_from(supplied);
        for param in &function.generics {
            let Some(definition) = self.resolve(param.name.span) else {
                continue;
            };
            if let Some(argument) = supplied.get(&definition) {
                self.validate_static_checks(&mut local, param, argument, span);
            }
            if let Some(GenericValue::Type(actual)) = supplied.get(&definition) {
                let actual = self.normalize(actual);
                let diags_before = self.diagnostics.len();
                self.check_domain_bound(caller, &mut local, param, &actual, span);
                if self.diagnostics.len() == diags_before
                    && matches!(actual, Ty::Infer(_))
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
                    if matches!(ty.erased_base(), Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
            )
        {
            return;
        }
        let param_guards: Vec<syntax::Path> = self
            .ast(parameter.name.span.file)
            .generic_param_named_guards(parameter)
            .into_iter()
            .cloned()
            .collect();
        let has_explicit_base = parameter.bound.iter().any(|&b| {
            !matches!(
                self.ast(parameter.name.span.file).ty(b).value,
                syntax::Type::Refined(None, _)
            )
        });
        let skip = if has_explicit_base && matches!(value, GenericValue::Data(_)) {
            self.count_leading_type_pipe_guards(&param_guards)
        } else {
            0
        };
        for check in param_guards.get(skip..).unwrap_or(&[]) {
            self.apply_static_check(env, check, &value, span);
        }
    }

    pub(crate) fn specialize_meta_call(
        &mut self,
        caller: &Env,
        target: DefinitionId,
        generics: &HashMap<DefinitionId, GenericValue>,
        application: &crate::staging::Application<'_>,
        result: &Ty,
    ) -> Ty {
        let def = self.hir.definition(target);
        let Some(stmt) = def.stmt else {
            return result.clone();
        };
        let StmtKind::Function(function) = &self.ast(def.name.span.file).stmt(stmt).value.kind
        else {
            return result.clone();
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
        self.specialize_meta_parameters(
            caller,
            local,
            def.name.span,
            &function.signature.params,
            application,
            result,
        )
    }

    pub(crate) fn specialize_meta_parameters(
        &mut self,
        caller: &Env,
        mut local: Env,
        target: Span,
        parameters: &[syntax::Parameter],
        application: &crate::staging::Application<'_>,
        result: &Ty,
    ) -> Ty {
        use crate::staging::{MetaCall, StaticBinding, StaticInput};
        let span = application.span;
        local.ctx.phase = Phase::TypeEval;
        let callee = local.clone();
        let mut bindings = Vec::new();
        let mut aliases = BTreeMap::new();
        for (index, parameter) in parameters.iter().enumerate().filter(|(_, p)| p.is_meta) {
            let input = application.inputs.get(&index).cloned().or_else(|| {
                if application.supplied.get(index) != Some(&true)
                    && let Some(default) = parameter.default
                {
                    self.stage_static_argument(&local, default, false)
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
                && caller.generics.meta_keys.contains_key(&source)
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
        let result = self.specialize_projections(&mut local, &self.normalize(result), span);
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
        let def = self.hir.definition(check);
        if matches!(def.kind, DefinitionKind::Primitive(_)) {
            return;
        }
        let Some(stmt) = def.stmt else { return };
        let file = def.name.span.file;
        let StmtKind::Type(declaration) = &self.ast(file).stmt(stmt).value.kind else {
            self.error(
                Code::E0306,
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
                        Code::E0323,
                        call_span,
                        format!(
                            "static value {} does not satisfy range check '{}'",
                            val, declaration.name.value
                        ),
                    );
                }
            } else {
                self.error(
                    Code::E0306,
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
        let TypeDefinition::Function(parameters, body) = &declaration.definition else {
            self.error(
                Code::E0306,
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
            (GenericValue::Type(_), Value::Type(_) | Value::Bool(false)) => {
                if hit_sealed {
                    self.error(Code::E0308, span, "type representation is sealed");
                } else {
                    self.error(Code::E0301, span, "type rejected by static check");
                }
            }
            (GenericValue::Type(_), _) => {
                self.error(
                    Code::E0306,
                    span,
                    "static type check must return a type value or bool",
                );
            }
            (_, Value::Bool(true)) => {}
            (_, Value::Bool(false)) => {
                self.error(Code::E0323, span, "value rejected by static check");
            }
            _ => self.error(Code::E0306, span, "static value check must return `bool`"),
        }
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
            if args.len() > fun.generics.len() {
                self.error(Code::E0340, span, "too many generic arguments");
            }
            for (index, param) in fun.generics.iter().enumerate() {
                if let Some(id) = self.resolve(param.name.span) {
                    let argument = match args.get(index) {
                        Some(arg) => self.generic_argument(env, param, arg, span),
                        None if param.is_effect => {
                            GenericValue::Effects(crate::EffectRow::infer(self.fresh_effect()))
                        }
                        None => GenericValue::Type(self.fresh()),
                    };
                    generics.insert(id, argument);
                }
            }
        }
        generics
    }
}
