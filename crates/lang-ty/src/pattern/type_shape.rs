use std::collections::HashSet;

use lang_source::diag::Code;
use lang_syntax::syntax::{Mode, Pattern, PatternId, Type, TypeId};

use crate::{
    GenericValue, Ty,
    check::{Checker, Env},
};

impl Checker<'_> {
    pub(crate) fn refine_type_arm(
        &mut self,
        local: &mut Env,
        pattern: PatternId,
        input: &Ty,
        covered: &HashSet<String>,
    ) {
        let Ty::TypeValue(Some(target)) = input else {
            return;
        };
        let Ty::Param(parameter) = **target else {
            return;
        };
        let ast = self.ast(local.ctx.file);
        let expand_type = |checker: &mut Self, env: &mut Env, ty_id: TypeId| -> Vec<Ty> {
            let prev = env.flags.allow_domain;
            env.flags.allow_domain = true;
            let ty = checker.type_expr(env, ty_id);
            env.flags.allow_domain = prev;
            match checker.normalize(&ty) {
                Ty::Domain(members) => members,
                Ty::Never => Vec::new(),
                other => vec![other],
            }
        };
        let facts: Vec<_> = match &ast.pattern(pattern).value {
            Pattern::Type(ty) if !self.is_pattern_only_type(local, *ty) => {
                expand_type(self, local, *ty)
            }
            Pattern::Type(ty_id) => {
                local.generics_mut().pattern_narrowed.insert(parameter);
                let mut bound_pat_defs = Vec::new();
                self.collect_pattern_type_bindings(local.ctx.file, *ty_id, &mut bound_pat_defs);
                local.generics_mut().pattern_narrowed.extend(bound_pat_defs);
                if let Type::TypeFn {
                    any_params: false,
                    params,
                    result,
                } = ast.ty(*ty_id).value.clone()
                {
                    let mut refined_params = Vec::with_capacity(params.len());
                    for p in params {
                        let pt = match &self.ast(local.ctx.file).ty(p).value {
                            Type::PatternWildcard => Ty::Unknown,
                            Type::PatternBinding(name) => {
                                self.resolve(name.span).map_or(Ty::Unknown, Ty::Param)
                            }
                            _ if !self.is_pattern_only_type(local, p) => self.type_expr(local, p),
                            _ => Ty::Unknown,
                        };
                        refined_params.push(pt);
                    }
                    let refined_res = match &self.ast(local.ctx.file).ty(result).value {
                        Type::PatternWildcard => Ty::Unknown,
                        Type::PatternBinding(name) => {
                            self.resolve(name.span).map_or(Ty::Unknown, Ty::Param)
                        }
                        _ if !self.is_pattern_only_type(local, result) => {
                            self.type_expr(local, result)
                        }
                        _ => Ty::Unknown,
                    };
                    vec![Ty::TypeFn {
                        params: refined_params,
                        result: Box::new(refined_res),
                    }]
                } else if let Type::NominalPattern { payload, .. } = ast.ty(*ty_id).value.clone() {
                    let inner_ty = match &self.ast(local.ctx.file).ty(payload).value {
                        Type::PatternWildcard => Ty::Unknown,
                        Type::PatternBinding(name) => {
                            self.resolve(name.span).map_or(Ty::Unknown, Ty::Param)
                        }
                        _ if !self.is_pattern_only_type(local, payload) => {
                            self.type_expr(local, payload)
                        }
                        _ => Ty::Unknown,
                    };
                    local
                        .generics_mut()
                        .nominal_inner
                        .get_or_insert_with(Box::default)
                        .insert(parameter, inner_ty);
                    Vec::new()
                } else if self.is_reifiable_pattern_type(local, *ty_id) {
                    let prev_reify =
                        std::mem::replace(&mut local.flags.reify_pattern_bindings, true);
                    let prev_domain = std::mem::replace(&mut local.flags.allow_domain, true);
                    let reified = self.type_expr(local, *ty_id);
                    local.flags.allow_domain = prev_domain;
                    local.flags.reify_pattern_bindings = prev_reify;
                    match self.normalize(&reified) {
                        Ty::Domain(members) => members,
                        Ty::Never => Vec::new(),
                        other => vec![other],
                    }
                } else {
                    Vec::new()
                }
            }
            Pattern::Or(items) => {
                let ids: Vec<_> = items
                    .iter()
                    .filter_map(|&item| match ast.pattern(item).value {
                        Pattern::Type(id) if !self.is_pattern_only_type(local, id) => Some(id),
                        _ => None,
                    })
                    .collect();
                let mut out = Vec::new();
                for id in ids {
                    out.extend(expand_type(self, local, id));
                }
                out
            }
            _ => local
                .generics
                .domains
                .get(&parameter)
                .into_iter()
                .flatten()
                .filter(|ty| !covered.contains(&ty.display(self.hir).to_string()))
                .cloned()
                .collect(),
        };
        if let [ty] = facts.as_slice() {
            if !matches!(ty, Ty::Unknown | Ty::Param(_)) {
                local
                    .generics_mut()
                    .values
                    .insert(parameter, GenericValue::Type(ty.clone()));
            }
        } else if !facts.is_empty() {
            local.generics_mut().domains.insert(parameter, facts);
        }
        // Re-evaluate dependent generic bounds (e.g. `To: NextState<From>`) after narrowing.
        if !local.generics.dependent_bounds.is_empty() {
            let deps = local.generics.dependent_bounds.clone();
            for (dep_id, bound_ids) in deps {
                if local.generics.values.contains_key(&dep_id) {
                    continue;
                }
                if let Some(dom) = self.resolve_domain_bound(local, &bound_ids)
                    && !dom.iter().any(|t| matches!(t, Ty::Unknown))
                {
                    local.generics_mut().domains.insert(dep_id, dom);
                }
            }
        }
    }

    fn collect_pattern_type_bindings(
        &self,
        file: lang_source::span::FileId,
        id: TypeId,
        out: &mut Vec<lang_hir::DefinitionId>,
    ) {
        use lang_syntax::syntax::GenericArg;
        match &self.ast(file).ty(id).value {
            Type::PatternBinding(name) => {
                if let Some(def_id) = self.resolve(name.span) {
                    out.push(def_id);
                }
            }
            Type::Option(inner) | Type::Array(_, inner) => {
                self.collect_pattern_type_bindings(file, *inner, out);
            }
            Type::SizedArray { elem, .. } => {
                self.collect_pattern_type_bindings(file, *elem, out);
            }
            Type::Result(ok, err) | Type::Map(ok, _, err) => {
                self.collect_pattern_type_bindings(file, *ok, out);
                self.collect_pattern_type_bindings(file, *err, out);
            }
            Type::Tuple(items) => {
                for (_, ty) in items {
                    self.collect_pattern_type_bindings(file, *ty, out);
                }
            }
            Type::TypeSet(members) => {
                for &m in members {
                    self.collect_pattern_type_bindings(file, m, out);
                }
            }
            Type::Record { fields, tail } => {
                for f in fields {
                    self.collect_pattern_type_bindings(file, f.ty, out);
                }
                if let Some(lang_syntax::syntax::FieldTail::Named(name)) = tail
                    && let Some(def_id) = self.resolve(name.span)
                {
                    out.push(def_id);
                }
            }
            Type::NominalPattern { outer, payload } => {
                if let Some(name) = outer
                    && let Some(def_id) = self.resolve(name.span)
                {
                    out.push(def_id);
                }
                self.collect_pattern_type_bindings(file, *payload, out);
            }
            Type::SumPattern {
                outer, variants, ..
            } => {
                if let Some(name) = outer
                    && let Some(def_id) = self.resolve(name.span)
                {
                    out.push(def_id);
                }
                for v in variants {
                    if let Some(payload) = &v.payload {
                        for &t in payload {
                            self.collect_pattern_type_bindings(file, t, out);
                        }
                    }
                }
            }
            Type::TypeFn { params, result, .. } => {
                for &p in params {
                    self.collect_pattern_type_bindings(file, p, out);
                }
                self.collect_pattern_type_bindings(file, *result, out);
            }
            Type::TypeValue(Some(inner)) => {
                self.collect_pattern_type_bindings(file, *inner, out);
            }
            Type::CallablePattern { params, result, .. } => {
                for (_, t) in params {
                    self.collect_pattern_type_bindings(file, *t, out);
                }
                self.collect_pattern_type_bindings(file, *result, out);
            }
            Type::Named(path) => {
                for seg in &path.segments {
                    for arg in &seg.arguments {
                        if let GenericArg::Type(t) = arg {
                            self.collect_pattern_type_bindings(file, *t, out);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn is_pattern_only_type(&self, env: &Env, id: TypeId) -> bool {
        use lang_syntax::syntax::GenericArg;
        match &self.ast(env.ctx.file).ty(id).value {
            Type::TupleAny
            | Type::CallablePattern { .. }
            | Type::PatternBinding(_)
            | Type::PatternWildcard
            | Type::PatternLiteral(_) => true,
            Type::Option(inner) => self.is_pattern_only_type(env, *inner),
            Type::TypeSet(members) => members.iter().any(|&m| self.is_pattern_only_type(env, m)),
            Type::Result(ok, err) => {
                self.is_pattern_only_type(env, *ok) || self.is_pattern_only_type(env, *err)
            }
            Type::Array(storage, item) => {
                storage.bind_mode || self.is_pattern_only_type(env, *item)
            }
            Type::Map(key, storage, val) => {
                storage.bind_mode
                    || self.is_pattern_only_type(env, *key)
                    || self.is_pattern_only_type(env, *val)
            }
            Type::Tuple(items) => items
                .iter()
                .any(|(storage, item)| storage.bind_mode || self.is_pattern_only_type(env, *item)),
            Type::Record { fields, tail } => {
                tail.is_some()
                    || fields.iter().any(|field| {
                        field.storage.bind_mode || self.is_pattern_only_type(env, field.ty)
                    })
            }
            Type::NominalPattern { .. } | Type::SumPattern { .. } => true,
            Type::TypeFn {
                any_params,
                params,
                result,
            } => {
                *any_params
                    || params.iter().any(|&p| self.is_pattern_only_type(env, p))
                    || self.is_pattern_only_type(env, *result)
            }
            Type::TypeValue(Some(inner)) => self.is_pattern_only_type(env, *inner),
            Type::Named(path) => {
                if let Some(def_id) = self.resolve(path.span)
                    && self.is_key_guard_def(def_id, &mut HashSet::new())
                {
                    return true;
                }
                path.segments.last().is_some_and(|seg| {
                    seg.arguments.iter().any(|arg| match arg {
                        GenericArg::Type(ty) => self.is_pattern_only_type(env, *ty),
                        GenericArg::Mode(storage) => storage.bind_mode || storage.bind_slot,
                        GenericArg::Value(_) | GenericArg::Effect(..) => false,
                    })
                })
            }
            _ => false,
        }
    }

    pub(crate) fn is_reifiable_pattern_type(&self, env: &Env, id: TypeId) -> bool {
        use lang_syntax::syntax::GenericArg;
        match &self.ast(env.ctx.file).ty(id).value {
            Type::PatternBinding(_) => true,
            Type::TupleAny
            | Type::CallablePattern { .. }
            | Type::NominalPattern { .. }
            | Type::SumPattern { .. }
            | Type::PatternWildcard
            | Type::PatternLiteral(_) => false,
            Type::Option(inner) => self.is_reifiable_pattern_type(env, *inner),
            Type::TypeSet(members) => members
                .iter()
                .all(|&m| self.is_reifiable_pattern_type(env, m)),
            Type::Result(ok, err) => {
                self.is_reifiable_pattern_type(env, *ok)
                    && self.is_reifiable_pattern_type(env, *err)
            }
            Type::Array(storage, item) => {
                !storage.bind_mode && self.is_reifiable_pattern_type(env, *item)
            }
            Type::Map(key, storage, val) => {
                !storage.bind_mode
                    && self.is_reifiable_pattern_type(env, *key)
                    && self.is_reifiable_pattern_type(env, *val)
            }
            Type::Tuple(items) => items.iter().all(|(storage, item)| {
                !storage.bind_mode && self.is_reifiable_pattern_type(env, *item)
            }),
            Type::Record { fields, tail } => {
                tail.is_none()
                    && fields.iter().all(|field| {
                        !field.storage.bind_mode && self.is_reifiable_pattern_type(env, field.ty)
                    })
            }
            Type::Named(path) => {
                if let Some(def_id) = self.resolve(path.span)
                    && self.is_key_guard_def(def_id, &mut HashSet::new())
                {
                    return false;
                }
                path.segments.last().is_some_and(|seg| {
                    seg.arguments.iter().all(|arg| match arg {
                        GenericArg::Type(ty) => self.is_reifiable_pattern_type(env, *ty),
                        GenericArg::Mode(storage) => !storage.bind_mode && !storage.bind_slot,
                        GenericArg::Value(_) | GenericArg::Effect(..) => true,
                    })
                })
            }
            _ => !self.is_pattern_only_type(env, id),
        }
    }

    pub(super) fn is_bare_wildcard_slot(
        &self,
        env: &Env,
        storage: &lang_syntax::syntax::Storage,
        ty_id: TypeId,
    ) -> bool {
        !storage.variable
            && storage.mode == Mode::Plain
            && storage.mode_path.is_none()
            && !storage.bind_mode
            && storage.keyword_span.is_none()
            && storage.mode_span.is_none()
            && matches!(
                self.ast(env.ctx.file).ty(ty_id).value,
                Type::PatternWildcard
            )
    }

    pub(crate) fn type_pattern_shape_key(&mut self, env: &Env, id: TypeId) -> String {
        use lang_syntax::syntax::{FieldTail, GenericArg};
        if !self.is_pattern_only_type(env, id) {
            return self
                .type_expr(&mut env.clone(), id)
                .display(self.hir)
                .to_string();
        }
        let format_storage = |storage: &lang_syntax::syntax::Storage| -> String {
            let mut out = String::new();
            if storage.bind_slot {
                out.push_str("_ ");
            } else if storage.variable {
                out.push_str("var ");
            }
            if storage.bind_mode {
                out.push('_');
            } else {
                match storage.mode {
                    Mode::Plain => {}
                    Mode::Ref => out.push_str("ref"),
                    Mode::Mut => out.push_str("mut"),
                    Mode::Shared => out.push_str("^mut"),
                    Mode::New => out.push_str("new"),
                    Mode::Via => out.push_str("via"),
                }
            }
            out.trim().to_owned()
        };
        match &self.ast(env.ctx.file).ty(id).value {
            Type::PatternWildcard | Type::PatternBinding(_) => "_".into(),
            Type::PatternLiteral(lit) => lit.text.clone(),
            Type::Unit => "()".into(),
            Type::TupleAny => "(..)".into(),
            Type::TypeFn {
                any_params,
                params,
                result,
            } => {
                let p = if *any_params {
                    "..".to_owned()
                } else {
                    params
                        .iter()
                        .map(|&ty| self.type_pattern_shape_key(env, ty))
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                format!(
                    "type fn({p}) -> {}",
                    self.type_pattern_shape_key(env, *result)
                )
            }
            Type::CallablePattern {
                any_params,
                params,
                obligations,
                result_mode,
                result,
            } => {
                let kind = "fn";
                let p = if *any_params {
                    "..".to_owned()
                } else {
                    params
                        .iter()
                        .map(|(mode, ty)| {
                            let m = match mode {
                                Mode::Ref => "ref ",
                                Mode::Mut => "mut ",
                                Mode::Shared => "^mut ",
                                Mode::New => "new ",
                                Mode::Via => "via ",
                                _ => "",
                            };
                            format!("{m}{}", self.type_pattern_shape_key(env, *ty))
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                };
                let mut ob_env = env.clone();
                let effect_row = self.effect_row_from_paths(&mut ob_env, &obligations.effects);
                let mut eff_parts: Vec<String> = effect_row
                    .concrete
                    .iter()
                    .map(|e| format!("@{e}"))
                    .chain(
                        effect_row
                            .vars
                            .iter()
                            .map(|v| format!("@{}", self.hir.definition(*v).name.value)),
                    )
                    .collect();
                eff_parts.sort();
                eff_parts.dedup();
                if obligations.open_effects || effect_row.open {
                    eff_parts.push("@..".into());
                }
                if !obligations.forbids.is_empty() {
                    let (forbid_row, forbid_behaviors, forbid_all) =
                        self.expand_effect_paths(&mut ob_env, &obligations.forbids, true, true);
                    if forbid_all.is_some() {
                        eff_parts.push("@no(all)".into());
                    } else {
                        let mut no_parts: Vec<String> = forbid_row.concrete;
                        for (b, _) in forbid_behaviors {
                            no_parts.push(b.as_str().to_owned());
                        }
                        no_parts.sort();
                        no_parts.dedup();
                        if !no_parts.is_empty() {
                            eff_parts.push(format!("@no({})", no_parts.join(",")));
                        }
                    }
                }
                if obligations.open_state {
                    eff_parts.push("&".into());
                }
                let mut state_parts: Vec<String> = self
                    .state_clauses_from_obligations(&mut ob_env, obligations)
                    .into_iter()
                    .map(|c| c.to_string())
                    .collect();
                state_parts.sort();
                state_parts.dedup();
                for s in state_parts {
                    eff_parts.push(format!("&{s}"));
                }
                let ob_str = if eff_parts.is_empty() {
                    String::new()
                } else {
                    format!(" {}", eff_parts.join(" "))
                };
                let rm = match result_mode {
                    Some(Mode::New) => "new ",
                    Some(Mode::Ref) => "ref ",
                    Some(Mode::Shared) => "^mut ",
                    Some(Mode::Via) => "via ",
                    _ => "",
                };
                format!(
                    "{kind}({p}){ob_str} -> {rm}{}",
                    self.type_pattern_shape_key(env, *result)
                )
            }
            Type::Option(inner) => format!("?{}", self.type_pattern_shape_key(env, *inner)),
            Type::Result(ok, err) => format!(
                "!<{}, {}>",
                self.type_pattern_shape_key(env, *ok),
                self.type_pattern_shape_key(env, *err)
            ),
            Type::Array(storage, item) => {
                let m = if self.is_bare_wildcard_slot(env, storage, *item) {
                    "_".to_owned()
                } else {
                    format_storage(storage)
                };
                format!("[{m}]{}", self.type_pattern_shape_key(env, *item))
            }
            Type::Map(key, storage, val) => {
                let m = if self.is_bare_wildcard_slot(env, storage, *val) {
                    "_".to_owned()
                } else {
                    format_storage(storage)
                };
                format!(
                    "[{}: {m} {}]",
                    self.type_pattern_shape_key(env, *key),
                    self.type_pattern_shape_key(env, *val)
                )
            }
            Type::Tuple(items) => {
                let parts: Vec<_> = items
                    .iter()
                    .map(|(_, item)| self.type_pattern_shape_key(env, *item))
                    .collect();
                format!("({})", parts.join(", "))
            }
            Type::Record { fields, tail } => {
                let mut parts: Vec<_> = fields
                    .iter()
                    .map(|field| {
                        let m = if self.is_bare_wildcard_slot(env, &field.storage, field.ty) {
                            "_".to_owned()
                        } else {
                            format_storage(&field.storage)
                        };
                        let t = self.type_pattern_shape_key(env, field.ty);
                        if m.is_empty() {
                            format!("{}: {t}", field.name.value)
                        } else {
                            format!("{m} {}: {t}", field.name.value)
                        }
                    })
                    .collect();
                parts.sort();
                if matches!(tail, Some(FieldTail::Open | FieldTail::Named(_))) {
                    parts.push("..".into());
                }
                format!(".{{ {} }}", parts.join(", "))
            }
            Type::NominalPattern { payload, .. } => {
                format!("_::({})", self.type_pattern_shape_key(env, *payload))
            }
            Type::SumPattern { variants, rest, .. } => {
                let mut parts: Vec<_> = variants
                    .iter()
                    .map(|variant| match &variant.payload {
                        None => variant.name.value.clone(),
                        Some(items) => {
                            let rendered: Vec<_> = items
                                .iter()
                                .map(|&item| self.type_pattern_shape_key(env, item))
                                .collect();
                            format!("{}({})", variant.name.value, rendered.join(", "))
                        }
                    })
                    .collect();
                parts.sort();
                if *rest {
                    parts.push("..".into());
                }
                format!("_::{{ {} }}", parts.join(", "))
            }
            Type::Named(path) => {
                let name = self
                    .resolve(path.span)
                    .map(|def_id| self.hir.definition(def_id).name.value.clone())
                    .or_else(|| path.segments.last().map(|s| s.name.value.clone()))
                    .unwrap_or_default();
                let args = path
                    .segments
                    .last()
                    .map_or(&[][..], |seg| seg.arguments.as_slice());
                if args.is_empty() {
                    name
                } else {
                    let rendered: Vec<_> = args
                        .iter()
                        .map(|arg| match arg {
                            GenericArg::Type(ty) => self.type_pattern_shape_key(env, *ty),
                            GenericArg::Mode(storage) => format_storage(storage),
                            GenericArg::Effect(paths, _) => {
                                if paths.is_empty() {
                                    "@".into()
                                } else {
                                    paths
                                        .iter()
                                        .map(|p| format!("@{}", crate::check::path_name(p)))
                                        .collect::<Vec<_>>()
                                        .join(" ")
                                }
                            }
                            GenericArg::Value(expr) => {
                                format!("val:{}", self.ast(env.ctx.file).expr(*expr).span.start)
                            }
                        })
                        .collect();
                    format!("{name}<{}>", rendered.join(", "))
                }
            }
            _ => "_".into(),
        }
    }

    pub(super) fn check_type_pattern_syntax(&mut self, env: &mut Env, id: TypeId) {
        use lang_syntax::syntax::GenericArg;
        let node = self.ast(env.ctx.file).ty(id);
        match &node.value {
            Type::Option(inner) => self.check_type_pattern_syntax(env, *inner),
            Type::Result(ok, err) => {
                self.check_type_pattern_syntax(env, *ok);
                self.check_type_pattern_syntax(env, *err);
            }
            Type::Array(_, item) => self.check_type_pattern_syntax(env, *item),
            Type::Map(key, _, val) => {
                self.check_type_pattern_syntax(env, *key);
                self.check_type_pattern_syntax(env, *val);
            }
            Type::Tuple(items) => {
                for &(_, item) in items {
                    self.check_type_pattern_syntax(env, item);
                }
            }
            Type::Record { fields, .. } => {
                for field in fields {
                    self.check_type_pattern_syntax(env, field.ty);
                }
            }
            Type::CallablePattern {
                params,
                obligations,
                result,
                ..
            } => {
                for &(_, ty) in params {
                    self.check_type_pattern_syntax(env, ty);
                }
                for clause in &obligations.state {
                    let invalid = match clause.kind {
                        lang_syntax::syntax::StateKind::Environment
                        | lang_syntax::syntax::StateKind::Detach => clause
                            .bindings
                            .iter()
                            .any(|(_, path)| !path.segments.is_empty()),
                        lang_syntax::syntax::StateKind::NoUp
                        | lang_syntax::syntax::StateKind::Env => false,
                    };
                    if invalid {
                        self.error(
                            Code::E0538,
                            clause.span,
                            "callable type pattern cannot name '&up(...)' or '&detach(...)' bindings",
                        );
                    }
                }
                self.check_type_pattern_syntax(env, *result);
            }
            Type::NominalPattern { payload, .. } => {
                self.check_type_pattern_syntax(env, *payload);
            }
            Type::TypeFn { params, result, .. } => {
                for &p in params {
                    self.check_type_pattern_syntax(env, p);
                }
                self.check_type_pattern_syntax(env, *result);
            }
            Type::TypeValue(Some(inner)) => {
                self.check_type_pattern_syntax(env, *inner);
            }
            Type::SumPattern { variants, .. } => {
                for variant in variants {
                    for &ty in variant.payload.iter().flatten() {
                        self.check_type_pattern_syntax(env, ty);
                    }
                }
            }
            Type::Named(path) => {
                let args = path
                    .segments
                    .last()
                    .map_or(&[][..], |seg| seg.arguments.as_slice());
                for arg in args {
                    if let GenericArg::Type(ty) = arg {
                        self.check_type_pattern_syntax(env, *ty);
                    }
                }
            }
            _ => {}
        }
    }
}
