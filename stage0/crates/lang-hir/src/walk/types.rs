use std::collections::HashSet;

use lang_source::diag::Code;
use lang_syntax::macro_syntax::{FragmentKind, MacroPosition};
use lang_syntax::syntax::{
    FieldTail, GenericArg, Name, Path, RepVisibility, Storage, Type, TypeId, Visibility,
};

use super::{Frame, Walk};
use crate::{DefinitionKind, Program, Target};

impl Program {
    /// Recognise an intrinsic structural contract only after lexical resolution.
    /// A user type with the same spelling retains its own declaration identity.
    pub fn fragment_kind(&self, path: &Path) -> Option<FragmentKind> {
        match path.segments.as_slice() {
            [name] if name.name.value == "quote" => Some(FragmentKind::Expression),
            [module, kind] if self.resolve(path.span).is_none() => {
                let position = MacroPosition::from_type_name(&kind.name.value)?;
                match self.resolve(module.name.span) {
                    None if module.name.value == "Macro" => Some(FragmentKind::Position(position)),
                    Some(target)
                        if target.module().is_some_and(|scope| {
                            self.modules.get(std::path::Path::new("std/macro")) == Some(&scope)
                        }) =>
                    {
                        Some(FragmentKind::Position(position))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }
}

impl Walk<'_> {
    fn walk_fragment_type(&mut self, path: &Path) -> bool {
        let arguments = match path.segments.as_slice() {
            [name] if name.name.value == "quote" => &name.arguments,
            [module, kind]
                if module.arguments.is_empty()
                    && MacroPosition::from_type_name(&kind.name.value).is_some() =>
            {
                let scope = self.definition_scope(module.name.span);
                let target = self
                    .frames
                    .iter()
                    .rev()
                    .find_map(|frame| {
                        frame
                            .bound
                            .get(&module.name.value)
                            .copied()
                            .map(Target::Def)
                            .or_else(|| frame.imported.get(&module.name.value).copied())
                    })
                    .or_else(|| {
                        self.program
                            .lookup(scope, scope, &module.name, Code::E0204)
                            .ok()
                    });
                if let Some(target) = target {
                    let Some(namespace) = self.program.namespace(target) else {
                        return false;
                    };
                    if self.program.modules.get(std::path::Path::new("std/macro"))
                        != Some(&namespace)
                    {
                        return false;
                    }
                    self.record(&module.name, target);
                } else if module.name.value != "Macro" {
                    return false;
                }
                &kind.arguments
            }
            _ => return false,
        };
        for argument in arguments {
            self.argument(argument);
        }
        true
    }

    fn sum_literal_items(&mut self, items: &[lang_syntax::syntax::SumLiteralItem]) {
        for item in items {
            match item {
                lang_syntax::syntax::SumLiteralItem::Static(variant) => match variant {
                    lang_syntax::syntax::Variant::Constructor { payload, attrs, .. } => {
                        let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
                        for &attr in attrs {
                            self.expr(attr);
                        }
                        self.in_type_expr = prev_in_ty;
                        for &(ref storage, ty) in payload.iter().flatten() {
                            self.storage(storage);
                            self.ty(ty);
                        }
                    }
                    lang_syntax::syntax::Variant::Spread(ty) => self.ty(*ty),
                },
                lang_syntax::syntax::SumLiteralItem::Expansion(expansion) => match expansion {
                    lang_syntax::syntax::TemplateExpansion::Each {
                        pattern,
                        source,
                        items,
                        ..
                    } => {
                        let previous = std::mem::replace(&mut self.in_type_expr, false);
                        self.expr(*source);
                        self.in_type_expr = previous;
                        self.frames.push(Frame::default());
                        self.bind_pattern(*pattern, false);
                        self.sum_literal_items(items);
                        self.frames.pop();
                    }
                    lang_syntax::syntax::TemplateExpansion::Select {
                        condition, yes, no, ..
                    } => {
                        let previous = std::mem::replace(&mut self.in_type_expr, false);
                        self.condition_items(condition);
                        self.in_type_expr = previous;
                        self.sum_literal_items(yes);
                        self.sum_literal_items(no);
                    }
                },
                lang_syntax::syntax::SumLiteralItem::Generated { tag, payload } => {
                    let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
                    self.expr(*tag);
                    self.in_type_expr = prev_in_ty;
                    for &(ref storage, ty) in payload.iter().flatten() {
                        self.storage(storage);
                        self.ty(ty);
                    }
                }
            }
        }
    }

    pub(super) fn ty(&mut self, id: TypeId) {
        match &self.ast.ty(id).value {
            Type::Named(path) => {
                if !self.walk_fragment_type(path)
                    && self
                        .program
                        .file(path.span.file)
                        .inferred_template_parameter(path.span)
                        .is_none()
                {
                    self.path(path);
                }
            }
            Type::TypeValue(inner) => {
                if let Some(inner) = inner {
                    self.ty(*inner);
                }
            }
            Type::SumLiteral(items) => self.sum_literal_items(items),
            Type::PatternBinding(name) => {
                self.declare(name, DefinitionKind::Generic, None, false);
            }
            Type::Tuple(items) => {
                for (mode, id) in items {
                    self.storage(mode);
                    self.ty(*id);
                }
            }
            Type::Array(mode, id) => {
                self.storage(mode);
                self.ty(*id);
            }
            Type::Map(key, mode, value) => {
                self.ty(*key);
                self.storage(mode);
                self.ty(*value);
            }
            Type::Result(ok, err) => {
                self.ty(*ok);
                self.ty(*err);
            }
            Type::Option(id) => self.ty(*id),
            Type::Record { fields, tail } => {
                let defaults = fields.iter().any(|field| field.default.is_some());
                self.frames.push(Frame {
                    synthetic_labels: true,
                    ..Frame::default()
                });
                if defaults {
                    for field in fields {
                        if !self
                            .frames
                            .last()
                            .is_some_and(|frame| frame.future.contains_key(&field.name.value))
                        {
                            self.declare(&field.name, DefinitionKind::Local, None, true);
                        }
                    }
                }
                let mut names = HashSet::new();
                for field in fields {
                    let field_prev_exposure = self.exposure;
                    match field.visibility {
                        RepVisibility::Transparent => {}
                        RepVisibility::Package => {
                            self.exposure = self.exposure.min(Visibility::Package);
                        }
                        RepVisibility::Sub => {
                            self.exposure = Visibility::Private;
                        }
                    }
                    for &attr in &field.attrs {
                        self.expr(attr);
                    }
                    self.storage(&field.storage);
                    if !names.insert(&field.name.value) {
                        self.report(Code::E0210, field.name.span, "duplicate record field");
                    }
                    self.ty(field.ty);
                    if let Some(value) = field.default {
                        let previous = std::mem::replace(&mut self.field_default, true);
                        self.expr(value);
                        self.field_default = previous;
                    }
                    self.exposure = field_prev_exposure;
                    self.bind_name(&field.name, false);
                }
                self.frames.pop();
                if let Some(FieldTail::Named(name)) = tail {
                    self.resolve_name(name);
                }
            }
            Type::Mapped {
                storage,
                pattern,
                iterable,
                key,
                field,
            } => {
                let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
                self.expr(*iterable);
                self.in_type_expr = prev_in_ty;
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.storage(storage);
                let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
                self.expr(*key);
                self.in_type_expr = prev_in_ty;
                self.ty(*field);
                self.frames.pop();
            }
            Type::MappedTuple {
                storage,
                pattern,
                iterable,
                elem,
            } => {
                let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
                self.expr(*iterable);
                self.in_type_expr = prev_in_ty;
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.storage(storage);
                self.ty(*elem);
                self.frames.pop();
            }
            Type::Callable(signature) => {
                self.frames.push(Frame {
                    synthetic_labels: true,
                    ..Frame::default()
                });
                for parameter in &signature.params {
                    if let Some(name) = &parameter.name {
                        self.declare(name, DefinitionKind::Local, None, false);
                    }
                }
                self.signature(signature);
                self.frames.pop();
            }
            Type::TypeFn { params, result, .. } => {
                for &param in params {
                    self.ty(param);
                }
                self.ty(*result);
            }
            Type::Project { base, field } => {
                self.ty(*base);
                self.member(field);
            }
            Type::Raw(base) => self.ty(*base),
            Type::NominalPattern { payload, .. } => self.ty(*payload),
            Type::SumPattern { variants, .. } => {
                for variant in variants {
                    for &ty in variant.payload.iter().flatten() {
                        self.ty(ty);
                    }
                }
            }
            Type::TypeSet(members) => {
                for &m in members {
                    self.ty(m);
                }
            }
            Type::Refined(base, preds) => {
                if let Some(b) = base {
                    self.ty(*b);
                }
                if let Some(b) = base
                    && let Type::Record { fields, .. } = &self
                        .ast
                        .ty(crate::Program::peel_refined_ty(self.ast, *b))
                        .value
                    && !preds.is_empty()
                {
                    self.frames.push(Frame {
                        synthetic_labels: true,
                        ..Frame::default()
                    });
                    for field in fields {
                        let id = self.declare(&field.name, DefinitionKind::Local, None, false);
                        if let Some(frame) = self.frames.last_mut() {
                            frame.bound.insert(field.name.value.clone(), id);
                        }
                    }
                    for pred in preds {
                        self.refinement_pred(pred, true);
                    }
                    self.frames.pop();
                } else {
                    for pred in preds {
                        self.refinement_pred(pred, true);
                    }
                }
            }
            Type::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.expr(*s);
                }
                if let Some(e) = end {
                    self.expr(*e);
                }
            }
            Type::SizedArray { storage, len, elem } => {
                self.storage(storage);
                match len {
                    lang_syntax::syntax::ArrayLen::Expr(e) => self.expr(*e),
                    lang_syntax::syntax::ArrayLen::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.expr(*s);
                        }
                        if let Some(e) = end {
                            self.expr(*e);
                        }
                    }
                    lang_syntax::syntax::ArrayLen::PatternBinding(_)
                    | lang_syntax::syntax::ArrayLen::PatternWildcard => {}
                }
                self.ty(*elem);
            }
            Type::StaticExpr(expr) | Type::Macro(expr) => self.expr(*expr),
            Type::Unit
            | Type::TupleAny
            | Type::PatternWildcard
            | Type::PatternLiteral(_)
            | Type::Literal(_)
            | Type::CallablePattern { .. } => {}
        }
    }

    fn bind_type_pattern_name(&mut self, name: &Name, alias: bool, seen: &mut HashSet<String>) {
        if name.value == "_" {
            return;
        }
        if alias {
            self.resolve_name(name);
            return;
        }
        if !seen.insert(name.value.clone()) {
            self.report(
                Code::E0203,
                name.span,
                format!("duplicate binding {}", name.value),
            );
            return;
        }
        self.declare(name, DefinitionKind::Generic, None, false);
    }

    fn ty_pattern_storage(&mut self, storage: &Storage, alias: bool, seen: &mut HashSet<String>) {
        if storage.bind_slot
            && let Some(path) = &storage.slot_path
            && let [seg] = path.segments.as_slice()
        {
            self.bind_type_pattern_name(&seg.name, alias, seen);
            if let Some(res) = self.program.resolve(seg.name.span) {
                self.program.resolutions.insert(path.span, res);
            }
        }
        if storage.bind_mode
            && let Some(path) = &storage.mode_path
            && let [seg] = path.segments.as_slice()
        {
            self.bind_type_pattern_name(&seg.name, alias, seen);
            if let Some(res) = self.program.resolve(seg.name.span) {
                self.program.resolutions.insert(path.span, res);
            }
        } else if !storage.bind_slot && !storage.bind_mode {
            self.storage(storage);
        }
    }

    pub(super) fn ty_pattern(&mut self, id: TypeId, alias: bool, seen: &mut HashSet<String>) {
        match &self.ast.ty(id).value {
            Type::PatternBinding(name) => self.bind_type_pattern_name(name, alias, seen),
            Type::Named(path) => {
                self.resolve_path_with(path, Code::E0204, false, 0, |this, _, _, arg| match arg {
                    GenericArg::Type(ty) => this.ty_pattern(*ty, alias, seen),
                    GenericArg::Value(expr) => this.expr(*expr),
                    GenericArg::Mode(storage) => this.ty_pattern_storage(storage, alias, seen),
                    GenericArg::Effect(paths, _) => {
                        for p in paths {
                            this.resolve_effect_path(p);
                        }
                    }
                });
            }
            Type::Tuple(items) => {
                for (mode, id) in items {
                    self.ty_pattern_storage(mode, alias, seen);
                    self.ty_pattern(*id, alias, seen);
                }
            }
            Type::Array(mode, id) => {
                self.ty_pattern_storage(mode, alias, seen);
                self.ty_pattern(*id, alias, seen);
            }
            Type::SizedArray { storage, len, elem } => {
                self.ty_pattern_storage(storage, alias, seen);
                match len {
                    lang_syntax::syntax::ArrayLen::PatternBinding(name) => {
                        self.bind_type_pattern_name(name, alias, seen);
                    }
                    lang_syntax::syntax::ArrayLen::Expr(e) => self.expr(*e),
                    lang_syntax::syntax::ArrayLen::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.expr(*s);
                        }
                        if let Some(e) = end {
                            self.expr(*e);
                        }
                    }
                    lang_syntax::syntax::ArrayLen::PatternWildcard => {}
                }
                self.ty_pattern(*elem, alias, seen);
            }
            Type::Refined(base, preds) => {
                if let Some(b) = base {
                    self.ty_pattern(*b, alias, seen);
                }
                for pred in preds {
                    self.refinement_pred(pred, true);
                }
            }
            Type::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.expr(*s);
                }
                if let Some(e) = end {
                    self.expr(*e);
                }
            }
            Type::StaticExpr(expr) | Type::Macro(expr) => self.expr(*expr),
            Type::Literal(_) => {}
            Type::Map(key, mode, value) => {
                self.ty_pattern(*key, alias, seen);
                self.ty_pattern_storage(mode, alias, seen);
                self.ty_pattern(*value, alias, seen);
            }
            Type::Result(ok, err) => {
                self.ty_pattern(*ok, alias, seen);
                self.ty_pattern(*err, alias, seen);
            }
            Type::TypeSet(members) => {
                for &m in members {
                    self.ty_pattern(m, alias, seen);
                }
            }
            Type::Option(id) => self.ty_pattern(*id, alias, seen),
            Type::Record { fields, tail } => {
                for field in fields {
                    self.ty_pattern_storage(&field.storage, alias, seen);
                    self.ty_pattern(field.ty, alias, seen);
                }
                if let Some(FieldTail::Named(name)) = tail {
                    self.bind_type_pattern_name(name, alias, seen);
                }
            }
            Type::TypeFn { params, result, .. } => {
                for &ty in params {
                    self.ty_pattern(ty, alias, seen);
                }
                self.ty_pattern(*result, alias, seen);
            }
            Type::TypeValue(Some(inner)) => self.ty_pattern(*inner, alias, seen),
            Type::CallablePattern {
                params,
                obligations,
                result,
                ..
            } => {
                for (_, ty) in params {
                    self.ty_pattern(*ty, alias, seen);
                }
                self.obligations(obligations);
                self.ty_pattern(*result, alias, seen);
            }
            Type::NominalPattern { outer, payload } => {
                if let Some(name) = outer {
                    self.bind_type_pattern_name(name, alias, seen);
                }
                self.ty_pattern(*payload, alias, seen);
            }
            Type::SumPattern {
                outer, variants, ..
            } => {
                if let Some(name) = outer {
                    self.bind_type_pattern_name(name, alias, seen);
                }
                for variant in variants {
                    for &ty in variant.payload.iter().flatten() {
                        self.ty_pattern(ty, alias, seen);
                    }
                }
            }
            _ => self.ty(id),
        }
    }
}
