use std::collections::{BTreeMap, BTreeSet};

use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};

use lang_syntax::syntax::StmtKind;

use super::{DefinitionId, DefinitionKind, Program, Resolution};

impl Program {
    pub(super) fn check_effect_alias_cycles(&self, errors: &mut Vec<Diagnostic>) {
        let mut alias_edges: BTreeMap<DefinitionId, Vec<(DefinitionId, Span)>> = BTreeMap::new();
        for (id, def) in self.definitions() {
            if def.kind != DefinitionKind::EffectAlias {
                continue;
            }
            let file = self.file(def.name.span.file);
            if let Some(stmt) = def.stmt
                && let StmtKind::EffectAlias { items, .. } = &file.ast.stmt(stmt).value.kind
            {
                let mut targets = Vec::new();
                for item in items {
                    if let Some(Resolution::Definition(target)) = self.resolve(item.span)
                        && self.definition(target).kind == DefinitionKind::EffectAlias
                    {
                        targets.push((target, item.span));
                    }
                }
                alias_edges.insert(id, targets);
            }
        }
        fn visit(
            id: DefinitionId,
            edges: &BTreeMap<DefinitionId, Vec<(DefinitionId, Span)>>,
            active: &mut BTreeSet<DefinitionId>,
            done: &mut BTreeSet<DefinitionId>,
            errors: &mut Vec<Diagnostic>,
        ) {
            if done.contains(&id) {
                return;
            }
            active.insert(id);
            for &(next, span) in edges.get(&id).into_iter().flatten() {
                if active.contains(&next) {
                    errors.push(Diagnostic::error(Code::E0313, span, "cyclic effect alias"));
                    continue;
                }
                visit(next, edges, active, done, errors);
            }
            active.remove(&id);
            done.insert(id);
        }
        let mut active = BTreeSet::new();
        let mut done = BTreeSet::new();
        for &id in alias_edges.keys() {
            visit(id, &alias_edges, &mut active, &mut done, errors);
        }
    }
}
