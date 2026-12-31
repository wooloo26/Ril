//! Name bindings with separate visibility for the type and namespace.
//! Constructors of a file's matching sum are qualified members. They never
//! enter the lexical scope or participate in an implicit glob import.

use lang_source::diag::{Code, Diagnostic};
use lang_syntax::syntax::{Name, Visibility};

use super::{DefinitionId, DefinitionKind, Entry, Program, Resolution, ScopeId, Target};

impl Entry {
    pub(super) fn new(target: Target, visibility: Visibility) -> Self {
        Self {
            target,
            visibility,
            module_visibility: visibility,
        }
    }

    pub(super) fn path_visibility(self, target: Target) -> Visibility {
        if matches!(target, Target::Module(_) | Target::TypeAndModule(_, _)) {
            self.module_visibility
        } else {
            self.visibility
        }
    }

    pub(super) fn limit(self, cap: Visibility) -> Self {
        Self {
            visibility: self.visibility.min(cap),
            module_visibility: self.module_visibility.min(cap),
            ..self
        }
    }

    /// Select only those components which can be seen or re-exported at this level.
    pub(super) fn at(self, level: Visibility) -> Option<Self> {
        match self.target {
            Target::TypeAndModule(def, ns) => {
                match (level <= self.visibility, level <= self.module_visibility) {
                    (true, true) => Some(self),
                    (true, false) => Some(Self::new(Target::Def(def), self.visibility)),
                    (false, true) => Some(Self::new(Target::Module(ns), self.module_visibility)),
                    (false, false) => None,
                }
            }
            _ => (level <= self.visibility).then_some(self),
        }
    }

    pub(super) fn components(self) -> impl Iterator<Item = (Resolution, Visibility)> {
        let mut second = None;
        let first = match self.target {
            Target::TypeAndModule(def, ns) if self.visibility != self.module_visibility => {
                second = Some((Resolution::Module(ns), self.module_visibility));
                Resolution::Definition(def)
            }
            other => Resolution::from(other),
        };
        std::iter::once((first, self.visibility)).chain(second)
    }
}

impl Program {
    pub(super) fn view(&self, owner: ScopeId, caller: ScopeId, entry: Entry) -> Option<Entry> {
        let level = if self.is_same_or_ancestor(owner, caller) {
            Visibility::Private
        } else if self.scope(owner).package == self.scope(caller).package {
            Visibility::Package
        } else {
            Visibility::Public
        };
        entry.at(level)
    }

    fn components(&self, e: Entry) -> (Option<DefinitionId>, Option<ScopeId>) {
        match e.target {
            Target::Def(id) => match self.definition(id).kind {
                DefinitionKind::Namespace(ns) => (None, Some(ns)),
                _ => (Some(id), None),
            },
            Target::Module(ns) => (None, Some(ns)),
            Target::TypeAndModule(id, ns) => (Some(id), Some(ns)),
        }
    }

    fn companion(&self, ns: ScopeId) -> Option<DefinitionId> {
        let scope = self.scope(ns);
        scope.sub_stmt?;
        let name = &self.definition(*self.namespace_owner.get(&ns)?).name.value;
        let entry = scope.names.get(name)?;
        let def = Resolution::from(entry.target).definition()?;
        (entry.visibility != Visibility::Private && self.is_module_type(def)).then_some(def)
    }

    fn combine(&self, a: Entry, b: Entry) -> Option<Entry> {
        if a.target == b.target {
            return Some(Entry {
                target: a.target,
                visibility: a.visibility.max(b.visibility),
                module_visibility: a.module_visibility.max(b.module_visibility),
            });
        }
        let (at, am) = self.components(a);
        let (bt, bm) = self.components(b);
        if (at.is_some() && bt.is_some() && at != bt) || (am.is_some() && bm.is_some() && am != bm)
        {
            return None;
        }
        let def = at.or(bt)?;
        let ns = am.or(bm)?;
        let file_type = self.file_module_type(ns) == Some(def);
        if !file_type && self.companion(ns) != Some(def) {
            return None;
        }
        let namespace = am
            .map(|_| a.module_visibility)
            .max(bm.map(|_| b.module_visibility))?;
        let ty = at.map(|_| a.visibility).max(bt.map(|_| b.visibility))?;
        Some(Entry {
            target: Target::TypeAndModule(def, ns),
            // A file import already includes its public matching type.
            visibility: if file_type { ty.max(namespace) } else { ty },
            module_visibility: namespace,
        })
    }

    pub(super) fn insert(
        &mut self,
        scope: ScopeId,
        name: &Name,
        entry: Entry,
    ) -> Result<(), Diagnostic> {
        let duplicate = || {
            Diagnostic::error(
                Code::E0203,
                name.span,
                format!("duplicate or protected declaration {}", name.value),
            )
        };
        if name.value == "Super" {
            return Err(duplicate());
        }
        let binding = match self.scope(scope).names.get(&name.value).copied() {
            None => entry,
            Some(old) => self.combine(old, entry).ok_or_else(duplicate)?,
        };
        self.scope_mut(scope)
            .names
            .insert(name.value.clone(), binding);
        Ok(())
    }

    fn qualified_sum(&self, scope: ScopeId, caller: ScopeId) -> Option<ScopeId> {
        let def = if let Some(def) = self.file_module_type(scope) {
            def
        } else {
            let parent = self.scope(scope).parent?;
            let owner = self.namespace_owner.get(&scope)?;
            let name = &self.definition(*owner).name.value;
            let entry = *self.scope(parent).names.get(name)?;
            let Target::TypeAndModule(ty, ns) = self.view(parent, caller, entry)?.target else {
                return None;
            };
            if ns != scope {
                return None;
            }
            ty
        };
        match self.definition(def).kind {
            DefinitionKind::Sum(sum) => Some(sum),
            _ => None,
        }
    }

    /// Canonicalize constructor aliases before typing or lowering a dynamic
    /// selector. A module function with a different identity stays a function.
    pub fn sum_selector(
        &self,
        path: lang_source::span::Span,
        caller: ScopeId,
        member: &str,
    ) -> Option<(DefinitionId, &str)> {
        let target = self.resolve(path)?;
        let ns = match target {
            Resolution::TypeAndModule(_, ns) | Resolution::Module(ns) => ns,
            Resolution::Definition(id) => match self.definition(id).kind {
                DefinitionKind::Namespace(ns) => ns,
                _ => return None,
            },
        };
        let entry = self.view(ns, caller, self.member_entry(ns, caller, member)?)?;
        let id = Resolution::from(entry.target).definition()?;
        let variant = self.definition(id);
        let DefinitionKind::Variant(parent) = variant.kind else {
            return None;
        };
        Some((parent, variant.name.value.as_str()))
    }

    pub(super) fn validate_member_tables(&self, errors: &mut Vec<Diagnostic>) {
        for (index, table) in self.scopes.iter().enumerate() {
            let scope = ScopeId(index);
            let names = &table.names;
            if let Some((_, primary)) = self.file_type_entry(scope)
                && let Target::TypeAndModule(_, ns) = primary.target
                && ns != scope
                && primary.module_visibility != Visibility::Private
            {
                let span = self.namespace_owner.get(&ns).map_or_else(
                    || lang_source::span::Span::new(self.scope(scope).file, 0, 0),
                    |&owner| self.definition(owner).name.span,
                );
                errors.push(Diagnostic::error(
                    Code::E0203,
                    span,
                    "the file's matching type cannot introduce a second namespace",
                ));
            }
            let Some(sum) = self.qualified_sum(scope, scope) else {
                continue;
            };
            for (member, variant) in &self.scope(sum).names {
                if let Some(existing) = names.get(member)
                    && existing.target != variant.target
                    && let Target::Def(id) = variant.target
                {
                    errors.push(Diagnostic::error(
                        Code::E0203,
                        self.definition(id).name.span,
                        format!("constructor {member} conflicts with a namespace member"),
                    ));
                }
            }
        }
    }

    fn member_entry(&self, scope: ScopeId, caller: ScopeId, name: &str) -> Option<Entry> {
        let local = self.scope(scope).names.get(name);
        if local.is_some_and(|e| e.visibility == Visibility::Public)
            || self.is_same_or_ancestor(scope, caller)
        {
            return local.copied();
        }
        self.qualified_sum(scope, caller)
            .and_then(|sum| self.scope(sum).names.get(name))
            .or(local)
            .copied()
    }

    pub fn qualified_entries(
        &self,
        scope: ScopeId,
        caller: ScopeId,
    ) -> Vec<(String, Resolution, Visibility)> {
        let Some(sum) = self
            .qualified_sum(scope, caller)
            .filter(|_| !self.is_same_or_ancestor(scope, caller))
        else {
            return self.scope_entries(scope);
        };
        let mut entries = self.scope(scope).names.clone();
        entries.extend(self.scope(sum).names.clone());
        entries
            .into_iter()
            .flat_map(|(name, e)| {
                e.components()
                    .map(move |(item, vis)| (name.clone(), item, vis))
            })
            .collect()
    }

    pub(super) fn lookup_member(
        &self,
        caller: ScopeId,
        scope: ScopeId,
        name: &Name,
        missing: Code,
    ) -> Result<Entry, Diagnostic> {
        let entry = self
            .member_entry(scope, caller, &name.value)
            .ok_or_else(|| {
                Diagnostic::error(missing, name.span, format!("cannot resolve {}", name.value))
            })?;
        self.view(scope, caller, entry).ok_or_else(|| {
            Diagnostic::error(
                Code::E0201,
                name.span,
                format!("{} is private to its module", name.value),
            )
        })
    }
}
