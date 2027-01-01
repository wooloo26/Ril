use std::{collections::HashSet, sync::Arc};

use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::{
    macro_syntax::FragmentKind,
    syntax::{self, Member as Coordinate, Mode},
};

use crate::{
    AdtKind, GenericValue, Member, Ty, Value,
    check::{Checker, Env, Phase, transform},
};

impl Checker<'_> {
    pub(crate) fn build_insert_raw_fix(
        &self,
        file: FileId,
        search_start: usize,
        span: Span,
    ) -> Option<Fix> {
        let source = self.hir.file(file).source_text();
        let slice = source.get(search_start..span.end)?;
        let rel_dot = slice.find('.')?;
        let dot_pos = search_start + rel_dot;
        Some(Fix {
            id: "insert_nominal_raw".to_owned(),
            title: "insert '._' to access nominal representation".to_owned(),
            safety: FixSafety::Safe,
            kind: FixKind::SyntaxForm,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit {
                span: Span::new(file, dot_pos, dot_pos + 1),
                replacement: "._.".to_owned(),
            }],
            delta: None,
        })
    }

    pub(crate) fn project_raw_nominal(
        &mut self,
        env: &mut Env,
        raw_base_ty: &Ty,
        field: &Coordinate,
        raw_span: Span,
        span: Span,
        type_level: bool,
    ) -> (Ty, Ty) {
        let mut ty = self.normalize(raw_base_ty);
        while let Ty::Refined(inner, _) = ty {
            ty = self.normalize(&inner);
        }
        if let Coordinate::Computed(expr) = field
            && let syntax::Expr::Path(path) = &self.ast(env.ctx.file).expr(*expr).value
            && let Some(key) = self.resolve(path.span)
            && env
                .generics
                .meta_keys
                .get(&key)
                .is_some_and(|target| self.normalize(target) == ty)
            && !env.generics.values.contains_key(&key)
        {
            return (Ty::Unknown, Ty::Projection(Box::new(ty), key));
        }
        if let Ty::Param(id) = &ty {
            let id = *id;
            if let Some(GenericValue::Type(specialized)) = env.generics.values.get(&id) {
                ty = specialized.clone();
            }
        }
        if let Ty::Adt(adt) = &ty
            && adt.kind == AdtKind::Nominal
        {
            if !adt.is_payload_accessible_in(self.hir, env.effective_scope()) {
                self.error(Code::E0308, raw_span, "type representation is sealed");
                return (Ty::Unknown, Ty::Unknown);
            }
            match field {
                Coordinate::Name(name) => {
                    if !self.is_field_accessible_in(adt, &name.value, env.effective_scope()) {
                        self.error(Code::E0308, span, "field is sealed");
                        return (Ty::Unknown, Ty::Unknown);
                    }
                }
                Coordinate::Computed(_) | Coordinate::Index(_) => {
                    if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                        self.error(Code::E0308, raw_span, "type representation is sealed");
                        return (Ty::Unknown, Ty::Unknown);
                    }
                }
            }
            let rep_ty = if self.hir.unit_constructor(adt.definition) {
                Ty::Unit
            } else {
                self.representation(env, adt)
                    .map_or(Ty::Unknown, |rep| self.normalize(&rep).base_ty().clone())
            };
            let projected = self.project_with_base_end(
                env,
                field,
                &rep_ty,
                span,
                Some(raw_span.end),
                type_level,
            );
            return (rep_ty, projected);
        }
        let rep_ty = self.unwrap_raw_ty(env, raw_base_ty, raw_span);
        let projected =
            self.project_with_base_end(env, field, &rep_ty, span, Some(raw_span.end), type_level);
        (rep_ty, projected)
    }

    pub(crate) fn project(
        &mut self,
        env: &mut Env,
        field: &Coordinate,
        base: &Ty,
        span: Span,
        type_level: bool,
    ) -> Ty {
        self.project_with_base_end(env, field, base, span, None, type_level)
    }

    pub(crate) fn project_with_base_end(
        &mut self,
        env: &mut Env,
        field: &Coordinate,
        base: &Ty,
        span: Span,
        base_end: Option<usize>,
        type_level: bool,
    ) -> Ty {
        let mut ty = self.normalize(base);
        while let Ty::Refined(inner, _) = ty {
            ty = self.normalize(&inner);
        }
        if let Coordinate::Computed(expr) = field
            && let syntax::Expr::Path(path) = &self.ast(env.ctx.file).expr(*expr).value
            && let Some(key) = self.resolve(path.span)
            && env
                .generics
                .meta_keys
                .get(&key)
                .is_some_and(|target| self.normalize(target) == ty)
            && !env.generics.values.contains_key(&key)
        {
            return Ty::Projection(Box::new(ty), key);
        }
        if let Ty::Param(id) = &ty {
            let id = *id;
            if let Some(GenericValue::Type(specialized)) = env.generics.values.get(&id) {
                ty = specialized.clone();
            } else if let Some(domains) = env.generics.domains.get(&id)
                && let [record @ Ty::Record(_, _)] = domains.as_slice()
            {
                ty = record.clone();
            }
        }
        if let Ty::Adt(adt) = &ty {
            match adt.kind {
                AdtKind::Nominal => {
                    if !adt.is_payload_accessible_in(self.hir, env.effective_scope()) {
                        self.error(Code::E0308, span, "type representation is sealed");
                        return Ty::Unknown;
                    }
                    let adt_name = &self.hir.definition(adt.definition).name.value;
                    let mut diag = Diagnostic::error(
                        Code::E0337,
                        span,
                        format!(
                            "nominal type '{adt_name}' requires '._' to access its representation"
                        ),
                    )
                    .with_help("insert '._' before projecting into a nominal type");
                    if let Some(search_start) = base_end
                        && let Some(fix) = self.build_insert_raw_fix(span.file, search_start, span)
                    {
                        diag = diag.with_fix(fix);
                    }
                    self.error_diag(diag);
                    return Ty::Unknown;
                }
                AdtKind::Sum if type_level => {
                    if !adt.is_payload_accessible_in(self.hir, env.ctx.scope) {
                        self.error(Code::E0308, span, "type representation is sealed");
                        return Ty::Unknown;
                    }
                    let variant_name = match field {
                        Coordinate::Name(name) => Some(name.value.clone()),
                        Coordinate::Computed(expr) => {
                            let mut meta_env = env.clone();
                            meta_env.ctx.phase = Phase::MetaValue;
                            match self.eval_root(&meta_env, *expr, false) {
                                Some(Value::Str(s)) => Some(s),
                                Some(_) => {
                                    self.error(
                                        Code::E0337,
                                        span,
                                        "sum variant projection requires a string variant name",
                                    );
                                    return Ty::Unknown;
                                }
                                None => None,
                            }
                        }
                        Coordinate::Index(_) => None,
                    };
                    if let Some(variant_name) = variant_name {
                        let variants = self.sum_variants(adt);
                        if let Some(payload) = variants.get(&variant_name) {
                            return match payload.as_slice() {
                                [] => Ty::Unit,
                                [one] => one.clone(),
                                many => {
                                    Ty::Tuple(many.iter().cloned().map(Member::plain).collect())
                                }
                            };
                        }
                        self.error(
                            Code::E0336,
                            span,
                            format!("unknown sum variant {variant_name}"),
                        );
                        return Ty::Unknown;
                    }
                }
                _ => {}
            }
        }
        let coordinate = match field {
            Coordinate::Name(name) => Some(Value::Str(name.value.clone())),
            Coordinate::Index(name) => name.value.parse().ok().map(Value::Int),
            Coordinate::Computed(expr) => {
                let mut meta_env = env.clone();
                meta_env.ctx.phase = Phase::MetaValue;
                self.eval_root(&meta_env, *expr, false)
            }
        };
        match (&ty, coordinate) {
            (Ty::Fragment(kind, _), Some(Value::Str(name)))
                if !type_level && env.ctx.phase == Phase::MetaValue =>
            {
                let view = || Ty::Fragment(FragmentKind::View, Vec::new());
                let field = |key: &str, value| (key.to_owned(), Member::plain(value));
                match (kind, name.as_str()) {
                    (FragmentKind::Expression, "view") => view(),
                    (FragmentKind::View, "source") => Ty::Str,
                    (FragmentKind::View, "span") => Ty::Record(
                        ["start", "end", "line", "column"]
                            .map(|key| field(key, Ty::Int))
                            .into(),
                        false,
                    ),
                    (FragmentKind::View, "shape") => Ty::Record(
                        [
                            field("kind", Ty::Str),
                            field("operator", Ty::Str),
                            field("children", Ty::Array(Box::new(Member::plain(view())))),
                        ]
                        .into(),
                        false,
                    ),
                    _ => {
                        self.error(
                            Code::E0337,
                            span,
                            format!("unknown expression projection {name}"),
                        );
                        Ty::Unknown
                    }
                }
            }
            (Ty::Record(fields, open), Some(Value::Str(name))) => {
                fields.get(&name).map(|m| m.ty.clone()).unwrap_or_else(|| {
                    if !open {
                        self.error(Code::E0336, span, format!("unknown record field {name}"));
                    }
                    Ty::Unknown
                })
            }
            (Ty::Tuple(items), Some(Value::Int(index))) => {
                use num_traits::{Signed as _, ToPrimitive as _};
                if index.is_negative() {
                    self.error(Code::E0815, span, "negative static tuple coordinate");
                    return Ty::Unknown;
                }
                index
                    .to_usize()
                    .and_then(|index| items.get(index))
                    .map(|m| m.ty.clone())
                    .unwrap_or_else(|| {
                        self.error(Code::E0312, span, "tuple coordinate is out of bounds");
                        Ty::Unknown
                    })
            }
            (Ty::Record(..) | Ty::Tuple(_), None)
                if env.flags.checking_type_template || env.flags.checking_mapped_dependent =>
            {
                Ty::Unknown
            }
            (Ty::Record(..) | Ty::Tuple(_), None) => {
                self.error(Code::E0337, span, "projection coordinate must be static");
                Ty::Unknown
            }
            (Ty::Param(_), _) if env.flags.checking_mapped_dependent => Ty::Unknown,
            (Ty::Unknown | Ty::Never | Ty::Infer(_), _) => Ty::Unknown,
            _ => {
                self.error(
                    Code::E0337,
                    span,
                    "member projection requires a valid record or tuple coordinate",
                );
                Ty::Unknown
            }
        }
    }

    pub(crate) fn declare_meta_key(&mut self, env: &mut Env, parameter: &syntax::Parameter) {
        let Some(key) = parameter
            .name
            .as_ref()
            .and_then(|name| self.resolve(name.span))
        else {
            return;
        };
        self.staging.meta_parameters.insert(key);
        if let Some(ty_id) = parameter.ty
            && let Some(owner) =
                self.resolve_key_guard_owner_in_type(env, ty_id, &mut HashSet::new())
        {
            env.generics_mut().meta_keys.insert(key, owner);
        }
    }

    pub(crate) fn is_key_guard_def(
        &self,
        def_id: DefinitionId,
        visited: &mut HashSet<DefinitionId>,
    ) -> bool {
        if matches!(
            self.hir.std_type(def_id),
            Some(lang_hir::StdType::KeyOf | lang_hir::StdType::SumTagOf)
        ) {
            return true;
        }
        if !visited.insert(def_id) {
            return false;
        }
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let syntax::StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return false;
        };
        if decl.kind != syntax::TypeKind::Alias {
            return false;
        }
        match &decl.definition {
            syntax::TypeDefinition::Data(ty_id) => match &self.ast(file).ty(*ty_id).value {
                syntax::Type::Named(inner_path) => self
                    .resolve(inner_path.span)
                    .is_some_and(|inner_id| self.is_key_guard_def(inner_id, visited)),
                syntax::Type::Refined(_, preds) => preds.iter().any(|pred| {
                    matches!(pred, syntax::RefinementPred::Named(p)
                        if self.resolve(p.span).is_some_and(|id| self.is_key_guard_def(id, visited)))
                }),
                _ => false,
            },
            syntax::TypeDefinition::Function(_, _, body) => {
                let ast = self.ast(file);
                let mut cur = *body;
                while let syntax::Expr::Block {
                    statements,
                    helpers,
                } = &ast.expr(cur).value
                    && helpers.is_empty()
                    && let [only] = statements.as_slice()
                    && let syntax::StmtKind::Expr(inner) = ast.stmt(*only).value.kind
                {
                    cur = inner;
                }
                if let syntax::Expr::Path(inner_path) = &ast.expr(cur).value
                    && let Some(inner_id) = self.resolve(inner_path.span)
                {
                    return self.is_key_guard_def(inner_id, visited);
                }
                false
            }
            _ => false,
        }
    }

    fn resolve_key_guard_owner_in_type(
        &mut self,
        env: &mut Env,
        ty_id: syntax::TypeId,
        visited: &mut HashSet<DefinitionId>,
    ) -> Option<Ty> {
        let ty_node = self.ast(env.ctx.file).ty(ty_id).value.clone();
        match ty_node {
            syntax::Type::Refined(_, preds) => {
                for pred in &preds {
                    if let syntax::RefinementPred::Named(path) = pred
                        && let Some(owner) =
                            self.resolve_key_guard_owner(env, path, true, &mut HashSet::new())
                    {
                        return Some(owner);
                    }
                }
                None
            }
            syntax::Type::Named(path) => {
                let def_id = self.resolve(path.span)?;
                if !visited.insert(def_id) {
                    return None;
                }
                let def = self.hir.definition(def_id);
                let stmt = def.stmt?;
                let def_file = def.name.span.file;
                let def_scope = def.scope;
                let syntax::StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
                    return None;
                };
                if decl.kind != syntax::TypeKind::Alias {
                    return None;
                }
                let syntax::TypeDefinition::Data(inner_ty) = decl.definition else {
                    return None;
                };
                let args = path
                    .segments
                    .last()
                    .map_or(&[][..], |member| member.arguments.as_slice());
                let generics = decl.generics.clone();
                let mut local = Env::new(def_file, def_scope);
                local.ctx.phase = env.ctx.phase;
                local.generics_mut().values.clone_from(&env.generics.values);
                for (idx, param) in generics.iter().enumerate() {
                    if let Some(pid) = self.resolve(param.name.span)
                        && let Some(arg) = args.get(idx)
                    {
                        let ty = self.type_argument(env, arg);
                        local
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(ty));
                    }
                }
                let owner = self.resolve_key_guard_owner_in_type(&mut local, inner_ty, visited)?;
                Some(crate::check::substitute(&owner, &local.generics.values))
            }
            _ => None,
        }
    }

    fn resolve_key_guard_owner(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        piped: bool,
        visited: &mut HashSet<DefinitionId>,
    ) -> Option<Ty> {
        let def_id = self.resolve(path.span)?;
        let args = path
            .segments
            .last()
            .map_or(&[][..], |member| member.arguments.as_slice());
        if matches!(
            self.hir.std_type(def_id),
            Some(lang_hir::StdType::KeyOf | lang_hir::StdType::SumTagOf)
        ) {
            let owner_idx = if piped { 0 } else { 1 };
            let argument = args.get(owner_idx)?;
            return Some(self.type_argument(env, argument));
        }
        if !visited.insert(def_id) {
            return None;
        }
        let def = self.hir.definition(def_id);
        let stmt = def.stmt?;
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let syntax::StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return None;
        };
        if decl.kind != syntax::TypeKind::Alias {
            return None;
        }
        match decl.definition.clone() {
            syntax::TypeDefinition::Data(ty_id) => {
                let generics = decl.generics.clone();
                let mut local = Env::new(def_file, def_scope);
                local.ctx.phase = env.ctx.phase;
                local.generics_mut().values.clone_from(&env.generics.values);
                for (idx, param) in generics.iter().enumerate() {
                    if let Some(pid) = self.resolve(param.name.span)
                        && let Some(arg) = args.get(idx)
                    {
                        let ty = self.type_argument(env, arg);
                        local
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(ty));
                    }
                }
                let owner = match self.ast(def_file).ty(ty_id).value.clone() {
                    syntax::Type::Named(inner_path) => {
                        self.resolve_key_guard_owner(&mut local, &inner_path, piped, visited)?
                    }
                    _ => self.resolve_key_guard_owner_in_type(&mut local, ty_id, visited)?,
                };
                Some(crate::check::substitute(&owner, &local.generics.values))
            }
            syntax::TypeDefinition::Function(params, _, body) => {
                let mut cur = body;
                while let syntax::Expr::Block {
                    statements,
                    helpers,
                } = &self.ast(def_file).expr(cur).value
                    && helpers.is_empty()
                    && let [only] = statements.as_slice()
                    && let syntax::StmtKind::Expr(inner) = self.ast(def_file).stmt(*only).value.kind
                {
                    cur = inner;
                }
                let syntax::Expr::Path(inner_path) = self.ast(def_file).expr(cur).value.clone()
                else {
                    return None;
                };
                let skip = usize::from(piped);
                let mut local = Env::new(def_file, def_scope);
                local.ctx.phase = env.ctx.phase;
                local.generics_mut().values.clone_from(&env.generics.values);
                for (idx, param) in params.iter().skip(skip).enumerate() {
                    if let Some(pid) = self.resolve(param.name.span)
                        && let Some(arg) = args.get(idx)
                    {
                        let ty = self.type_argument(env, arg);
                        local
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(ty));
                    }
                }
                let owner =
                    self.resolve_key_guard_owner(&mut local, &inner_path, false, visited)?;
                Some(crate::check::substitute(&owner, &local.generics.values))
            }
            _ => None,
        }
    }

    fn has_key(&mut self, env: &Env, base: &Ty, key: &Value) -> bool {
        match (self.normalize(base), key) {
            (Ty::Record(fields, _), Value::Str(key)) => fields.contains_key(key),
            (Ty::Tuple(items), Value::Int(key)) => {
                use num_traits::ToPrimitive as _;
                key.to_usize().is_some_and(|index| index < items.len())
            }
            (Ty::Adt(adt), _)
                if adt.kind == AdtKind::Nominal
                    && self.is_fully_accessible_in(&adt, env.effective_scope()) =>
            {
                self.representation(env, &adt)
                    .is_some_and(|ty| self.has_key(env, &ty, key))
            }
            (Ty::Adt(adt), Value::Str(key))
                if adt.kind == AdtKind::Sum
                    && adt.is_payload_accessible_in(self.hir, env.effective_scope()) =>
            {
                self.sum_variants(&adt).contains_key(key)
            }
            (Ty::Unknown | Ty::Infer(_), _) => true,
            _ => false,
        }
    }

    pub(crate) fn specialize_projections(&mut self, env: &mut Env, ty: &Ty, span: Span) -> Ty {
        transform(ty, &mut |candidate| {
            let Ty::Projection(base, key) = candidate else {
                return None;
            };
            let Some(GenericValue::Data(key)) = env.generics.values.get(key) else {
                return None;
            };
            let field = match key {
                Value::Str(name) => Coordinate::Name(syntax::Name::new(name.clone(), span)),
                Value::Int(index) => Coordinate::Index(syntax::Name::new(index.to_string(), span)),
                _ => return Some(Ty::Unknown),
            };
            if !self.has_key(env, base, key) {
                return Some(Ty::Unknown);
            }
            if let Ty::Adt(adt) = self.normalize(base).base_ty()
                && adt.kind == AdtKind::Nominal
            {
                return Some(
                    self.project_raw_nominal(env, base, &field, span, span, true)
                        .1,
                );
            }
            Some(self.project(env, &field, base, span, true))
        })
    }

    pub(crate) fn is_must_consume_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        self.is_must_consume_ty_inner(env, ty, &mut visited)
    }

    fn is_must_consume_ty_inner(
        &mut self,
        env: &Env,
        ty: &Ty,
        visited: &mut HashSet<DefinitionId>,
    ) -> bool {
        match self.normalize(ty) {
            Ty::Refined(base, _) => self.is_must_consume_ty_inner(env, &base, visited),
            Ty::Callable(cb) => cb.is_linear,
            Ty::Array(member) => self.is_must_consume_ty_inner(env, &member.ty, visited),
            Ty::Map(key, member) => {
                self.is_must_consume_ty_inner(env, &key, visited)
                    || self.is_must_consume_ty_inner(env, &member.ty, visited)
            }
            Ty::Set(elem) => self.is_must_consume_ty_inner(env, &elem, visited),
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.is_must_consume_ty_inner(env, &item.ty, visited)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|field| self.is_must_consume_ty_inner(env, &field.ty, visited)),
            Ty::Adt(adt) => {
                if adt.is_linear || self.imported.must_consume.contains(&adt.definition) {
                    return true;
                }
                if adt.arguments.is_empty() && !visited.insert(adt.definition) {
                    return false;
                }
                if let Some(params) = self
                    .imported
                    .must_consume_params
                    .get(&adt.definition)
                    .cloned()
                    && params.into_iter().any(|idx| {
                        matches!(
                            adt.arguments.get(idx),
                            Some(GenericValue::Type(arg))
                                if self.is_must_consume_ty_inner(env, arg, visited)
                        )
                    })
                {
                    return true;
                }
                if self
                    .guards
                    .must_consume_active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !crate::nested_type_argument(outer, &adt))
                {
                    return false;
                }
                self.guards.must_consume_active.push(Arc::clone(&adt));
                let result = if adt.kind == AdtKind::Sum {
                    self.sum_variants(&adt)
                        .values()
                        .flatten()
                        .any(|payload| self.is_must_consume_ty_inner(env, payload, visited))
                } else {
                    self.representation(env, &adt)
                        .is_some_and(|rep| self.is_must_consume_ty_inner(env, &rep, visited))
                };
                self.guards.must_consume_active.pop();
                result
            }
            _ => false,
        }
    }

    pub(crate) fn eligible_key(&mut self, env: &Env, ty: &Ty) -> bool {
        self.key_shape(env, ty, &mut Vec::new())
    }

    fn key_shape(&mut self, env: &Env, ty: &Ty, active: &mut Vec<Arc<crate::Adt>>) -> bool {
        let immutable = |m: &Member| m.mode == crate::MemberMode::PLAIN;
        match self.normalize(ty) {
            Ty::Refined(base, _) => self.key_shape(env, &base, active),
            Ty::Literal(value) => self.key_shape(env, &Ty::literal_base(&value), active),
            Ty::F32 | Ty::F64 | Ty::Callable(_) | Ty::TypeValue(_) | Ty::Entity(_) => false,
            Ty::Infer(id) if self.is_float_infer(id) => false,
            Ty::Param(id) => {
                if !env.flags.shadow {
                    self.key_parameters.insert(id);
                }
                true
            }
            Ty::Array(member) => immutable(&member) && self.key_shape(env, &member.ty, active),
            Ty::Map(key, member) => {
                immutable(&member)
                    && self.key_shape(env, &key, active)
                    && self.key_shape(env, &member.ty, active)
            }
            Ty::Set(elem) => self.key_shape(env, &elem, active),
            Ty::Record(fields, open) => {
                !open
                    && fields
                        .values()
                        .all(|m| immutable(m) && self.key_shape(env, &m.ty, active))
            }
            Ty::Tuple(items) => items
                .iter()
                .all(|m| immutable(m) && self.key_shape(env, &m.ty, active)),
            Ty::Adt(adt) => {
                if adt.is_linear {
                    return false;
                }
                if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    if !meta.key_eligible {
                        return false;
                    }
                    let components = meta.key_components.clone();
                    return components.into_iter().all(|index| {
                        matches!(adt.arguments.get(index),
                        Some(GenericValue::Type(inner)) if self.key_shape(env, inner, active))
                    });
                }
                if active.iter().any(|outer| **outer == *adt) {
                    return true;
                }
                if crate::is_active_adt_cycle(active, &adt) {
                    return false;
                }
                active.push(adt.clone());
                let result = if adt.kind == AdtKind::Sum {
                    let variants = self.sum_variants(&adt);
                    let plain = self
                        .adts
                        .sum_variant_member_modes
                        .get(&adt.definition)
                        .is_none_or(|cases| {
                            cases
                                .values()
                                .flatten()
                                .all(|mode| *mode == crate::MemberMode::PLAIN)
                        });
                    plain
                        && variants
                            .values()
                            .flatten()
                            .all(|ty| self.key_shape(env, ty, active))
                } else if let Some(ty) = self.representation(env, &adt) {
                    self.key_shape(env, &ty, active)
                } else {
                    true
                };
                active.pop();
                result
            }
            _ => true,
        }
    }

    pub(crate) fn meta_exportable(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
        static_result: bool,
    ) -> bool {
        match self.normalize(ty) {
            // A generator result may stay in the active static computation.
            // The same data may not become a constant or a runtime snapshot.
            Ty::Fragment(..) => static_result,
            Ty::Callable(call) => {
                static_result
                    && call.result.contains_fragment()
                    && !call.is_linear
                    && !call.has_live_state()
                    && !call.open_effects
                    && call.effects.is_empty()
                    && call.effect_vars.is_empty()
            }
            Ty::TypeValue(_) | Ty::Entity(_) => false,
            Ty::Array(member) => {
                !matches!(member.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && self.meta_exportable(env, &member.ty, seen, static_result)
            }
            Ty::Map(key, member) => {
                !matches!(member.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && self.meta_exportable(env, &key, seen, static_result)
                    && self.meta_exportable(env, &member.ty, seen, static_result)
            }
            Ty::Set(elem) => self.meta_exportable(env, &elem, seen, static_result),
            Ty::Record(fields, _) => fields.values().all(|member| {
                !matches!(member.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && self.meta_exportable(env, &member.ty, seen, static_result)
            }),
            Ty::Tuple(items) => items
                .iter()
                .all(|member| self.meta_exportable(env, &member.ty, seen, static_result)),
            Ty::Adt(adt) => {
                if adt.is_linear {
                    return false;
                }
                if !seen.insert(adt.definition) {
                    return true;
                }
                let result = if adt.kind == AdtKind::Sum {
                    let variants = self.sum_variants(&adt);
                    if variants.is_empty()
                        && let Some(meta) = self.imported.type_meta.get(&adt.definition)
                    {
                        meta.meta_exportable
                    } else {
                        variants
                            .values()
                            .flatten()
                            .all(|payload| self.meta_exportable(env, payload, seen, static_result))
                    }
                } else if let Some(ty) = self.representation(env, &adt) {
                    self.meta_exportable(env, &ty, seen, static_result)
                } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    meta.meta_exportable
                } else {
                    true
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                result
            }
            Ty::Refined(base, _) => self.meta_exportable(env, &base, seen, static_result),
            _ => true,
        }
    }
}

impl crate::TypedProgram {
    /// Summarize a sealed representation with the same rule used for a local key.
    pub fn key_eligibility(&self, ty: &Ty, params: &[Option<DefinitionId>]) -> (bool, Vec<usize>) {
        let mut checker = Checker::for_static_evaluation(self);
        let scope = self.hir.prelude_scope();
        let env = Env::new(self.hir.scope_file(scope), scope);
        let eligible = checker.eligible_key(&env, ty);
        let required = params
            .iter()
            .enumerate()
            .filter_map(|(index, id)| {
                id.is_some_and(|id| checker.key_parameters.contains(&id))
                    .then_some(index)
            })
            .collect();
        (eligible, required)
    }
}
