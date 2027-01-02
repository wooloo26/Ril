use std::collections::HashSet;

use lang_source::diag::Code;
use lang_syntax::syntax::{Name, Pattern, PatternId};

use super::Walk;
use crate::{DefinitionKind, Resolution};

impl Walk<'_> {
    pub(super) fn bind_pattern(&mut self, id: PatternId, alias: bool) {
        let mut seen = HashSet::new();
        self.bind_pattern_in(id, alias, &mut seen);
    }

    fn bind_pattern_in(&mut self, id: PatternId, alias: bool, seen: &mut HashSet<String>) {
        match &self.ast.pattern(id).value {
            Pattern::Binding(storage, name) => {
                self.storage(storage);
                self.bind_pattern_name(name, alias, seen);
            }
            Pattern::Rest(Some(name)) => self.bind_pattern_name(name, alias, seen),
            Pattern::Tuple(children)
            | Pattern::Slice {
                elements: children, ..
            } => {
                for &item in children {
                    self.bind_pattern_in(item, alias, seen);
                }
            }
            Pattern::Or(children) => {
                let mut combined = seen.clone();
                for (index, &item) in children.iter().enumerate() {
                    let mut branch = seen.clone();
                    self.bind_pattern_in(item, alias || index > 0, &mut branch);
                    combined.extend(branch);
                }
                *seen = combined;
            }
            Pattern::Constructor(path, args) => {
                if args.is_none()
                    && let [only] = path.segments.as_slice()
                    && only.arguments.is_empty()
                    && only.name.value.contains('_')
                {
                    self.report(
                        Code::E0103,
                        path.span,
                        "uppercase constant cannot bind in a pattern",
                    );
                    return;
                }
                self.path(path);
                if args.is_none()
                    && let Some(Resolution::Definition(def_id)) = self.program.resolve(path.span)
                    && matches!(
                        self.program.definition(def_id).kind,
                        DefinitionKind::Constant | DefinitionKind::Local
                    )
                {
                    self.report(
                        Code::E0103,
                        path.span,
                        "uppercase constant cannot bind in a pattern",
                    );
                }
                for &arg in args.iter().flatten() {
                    self.bind_pattern_in(arg, alias, seen);
                }
            }
            Pattern::DynamicConstructor { path, tag, payload } => {
                self.path(path);
                self.expr(*tag);
                if let Some(p) = payload {
                    self.bind_pattern_in(*p, alias, seen);
                }
            }
            Pattern::Wrap(path, args) => {
                self.path(path);
                for &arg in args {
                    self.bind_pattern_in(arg, alias, seen);
                }
            }
            Pattern::Record { fields, rest } => {
                for field in fields {
                    self.storage(&field.storage);
                    if let Some(pattern) = field.pattern {
                        self.bind_pattern_in(pattern, alias, seen);
                    } else {
                        self.bind_pattern_name(&field.name, alias, seen);
                    }
                }
                if let Some(rest_name) = rest.binding() {
                    self.bind_pattern_name(rest_name, alias, seen);
                }
            }
            Pattern::Subset { ty, binding } => {
                self.ty(*ty);
                self.bind_pattern_in(*binding, alias, seen);
            }
            Pattern::Typed { pattern, ty } => {
                self.ty(*ty);
                self.bind_pattern_in(*pattern, alias, seen);
            }
            Pattern::Type(ty) => self.ty_pattern(*ty, alias, seen),
            Pattern::TypeBinding(name) => {
                self.declare(name, DefinitionKind::Generic, None, false);
            }
            Pattern::RangeBind { lo, hi, .. } => {
                self.bind_pattern_name(lo, alias, seen);
                self.bind_pattern_name(hi, alias, seen);
            }
            Pattern::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.expr(*s);
                }
                if let Some(e) = end {
                    self.expr(*e);
                }
            }
            Pattern::Macro(_)
                if self
                    .program
                    .file(self.ast.pattern(id).span.file)
                    .expansion_failed => {}
            Pattern::Macro(_) => self.report(
                Code::E0810,
                self.ast.pattern(id).span,
                "expected a fully expanded pattern",
            ),
            Pattern::Wildcard | Pattern::Unit | Pattern::Literal(_) | Pattern::Rest(None) => {}
        }
    }

    fn bind_pattern_name(&mut self, name: &Name, alias: bool, seen: &mut HashSet<String>) {
        if !seen.insert(name.value.clone()) {
            self.report(
                Code::E0347,
                name.span,
                format!("duplicate pattern binding {}", name.value),
            );
            return;
        }
        self.bind_name(name, alias);
    }

    pub(super) fn bind_name(&mut self, name: &Name, alias: bool) {
        if let Some(frame) = self.frames.last_mut() {
            if let Some(id) = frame.future.remove(&name.value) {
                frame.bound.insert(name.value.clone(), id);
            }
            if alias && let Some(&id) = frame.bound.get(&name.value) {
                self.program
                    .resolutions
                    .insert(name.span, Resolution::Definition(id));
                return;
            }
        }
        self.declare(name, DefinitionKind::Local, None, false);
    }

    pub(super) fn reserve_pattern(&mut self, id: PatternId) {
        let mut seen = HashSet::new();
        self.reserve_pattern_in(id, &mut seen);
    }

    fn reserve_pattern_in(&mut self, id: PatternId, seen: &mut HashSet<String>) {
        match &self.ast.pattern(id).value {
            Pattern::Binding(_, name) | Pattern::Rest(Some(name)) => {
                if seen.insert(name.value.clone()) {
                    self.declare(name, DefinitionKind::Local, None, true);
                }
            }
            Pattern::Tuple(children)
            | Pattern::Slice {
                elements: children, ..
            } => {
                for &item in children {
                    self.reserve_pattern_in(item, seen);
                }
            }
            Pattern::Or(children) => {
                if let Some(&item) = children.first() {
                    self.reserve_pattern_in(item, seen);
                }
            }
            Pattern::Constructor(_, args) => {
                for &arg in args.iter().flatten() {
                    self.reserve_pattern_in(arg, seen);
                }
            }
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.reserve_pattern_in(*p, seen);
            }
            Pattern::Wrap(_, args) => {
                for &arg in args {
                    self.reserve_pattern_in(arg, seen);
                }
            }
            Pattern::Record { fields, rest } => {
                for field in fields {
                    if let Some(pattern) = field.pattern {
                        self.reserve_pattern_in(pattern, seen);
                    } else if seen.insert(field.name.value.clone()) {
                        self.declare(&field.name, DefinitionKind::Local, None, true);
                    }
                }
                if let Some(rest_name) = rest.binding()
                    && seen.insert(rest_name.value.clone())
                {
                    self.declare(rest_name, DefinitionKind::Local, None, true);
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                self.reserve_pattern_in(*binding, seen);
            }
            _ => {}
        }
    }
}
