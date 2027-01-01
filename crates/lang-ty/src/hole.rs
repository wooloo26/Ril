use std::collections::HashSet;

use lang_hir::{DefinitionId, Program};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, ConditionItem, Expr, ExprId, GuardArm, MatchArm, Pattern, PatternId, StmtId,
    StmtKind,
};

use crate::{
    Ty,
    check::{Checker, Env},
    solver::{Atom, Place},
};

/// Context captured at an unfinished `...` expression hole (`E0360`) for interactive diagnostics and LSP hover.
#[derive(Clone, Debug, Default)]
pub struct HoleTypeInfo {
    pub expected: Option<Ty>,
    pub exit_obligations: Vec<String>,
    pub known_facts: Vec<String>,
    pub unreachable: bool,
    pub locals: Vec<(String, Ty)>,
    pub hidden_locals: usize,
    pub enclosing_effects: Vec<String>,
    pub enclosing_forbids: Vec<String>,
}

impl HoleTypeInfo {
    /// Renders structured diagnostic notes for `ril check` / CLI output.
    pub fn diagnostic_notes(&self, hir: &Program) -> Vec<String> {
        let mut notes = Vec::new();
        match &self.expected {
            Some(ty) => notes.push(format!("expected type: `{}`", ty.display(hir))),
            None => notes.push("expected type: unconstrained".to_owned()),
        }
        if !self.exit_obligations.is_empty() {
            notes.push(format!(
                "exit proof obligation(s): {}",
                self.exit_obligations.join("; ")
            ));
        }
        if self.unreachable {
            notes.push("known here: unreachable (contradictory branch)".to_owned());
        } else if !self.known_facts.is_empty() {
            notes.push(format!("known here: {}", self.known_facts.join(", ")));
        }
        if !self.locals.is_empty() {
            let mut rendered: Vec<String> = self
                .locals
                .iter()
                .map(|(name, ty)| format!("{name}: {}", ty.display(hir)))
                .collect();
            if self.hidden_locals > 0 {
                rendered.push(format!("... (+{} more)", self.hidden_locals));
            }
            notes.push(format!("in scope: {}", rendered.join(", ")));
        }
        if !self.enclosing_effects.is_empty() || !self.enclosing_forbids.is_empty() {
            let mut parts = Vec::new();
            parts.extend(self.enclosing_effects.iter().cloned());
            if !self.enclosing_forbids.is_empty() {
                parts.push(format!("@no({})", self.enclosing_forbids.join(", ")));
            }
            notes.push(format!("enclosing signature: {}", parts.join(" ")));
        }
        notes
    }
}

fn span_contains(outer: Span, inner: Span) -> bool {
    outer.file == inner.file && outer.start <= inner.start && inner.end <= outer.end
}

fn collect_pattern_defs(hir: &Program, ast: &Ast, pat_id: PatternId, out: &mut Vec<DefinitionId>) {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, name) => {
            if let Some(id) = hir.resolve(name.span).and_then(|r| r.definition()) {
                out.push(id);
            }
        }
        Pattern::RangeBind { lo, hi, .. } => {
            for name in [lo, hi] {
                if let Some(id) = hir.resolve(name.span).and_then(|r| r.definition()) {
                    out.push(id);
                }
            }
        }
        Pattern::Tuple(items)
        | Pattern::Slice {
            elements: items, ..
        }
        | Pattern::Wrap(_, items) => {
            for &p in items {
                collect_pattern_defs(hir, ast, p, out);
            }
        }
        Pattern::Record { fields, rest } => {
            for f in fields {
                if let Some(p) = f.pattern {
                    collect_pattern_defs(hir, ast, p, out);
                } else if let Some(id) = hir.resolve(f.name.span).and_then(|r| r.definition()) {
                    out.push(id);
                }
            }
            if let Some(name) = rest.binding()
                && let Some(id) = hir.resolve(name.span).and_then(|r| r.definition())
            {
                out.push(id);
            }
        }
        Pattern::Constructor(_, Some(payload)) => {
            for &p in payload {
                collect_pattern_defs(hir, ast, p, out);
            }
        }
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => {
            collect_pattern_defs(hir, ast, *p, out);
        }
        Pattern::Or(arms) => {
            if let Some(&first) = arms.first() {
                collect_pattern_defs(hir, ast, first, out);
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            collect_pattern_defs(hir, ast, *binding, out);
        }
        Pattern::Rest(Some(name)) => {
            if let Some(id) = hir.resolve(name.span).and_then(|r| r.definition()) {
                out.push(id);
            }
        }
        _ => {}
    }
}

fn collect_cond_defs(hir: &Program, ast: &Ast, cond: &Condition, out: &mut Vec<DefinitionId>) {
    for item in &cond.items {
        if let ConditionItem::Let { pattern, .. } = item {
            collect_pattern_defs(hir, ast, *pattern, out);
        }
    }
}

fn collect_locals_in_stmts(
    hir: &Program,
    ast: &Ast,
    stmts: &[StmtId],
    hole: Span,
    out: &mut Vec<DefinitionId>,
) -> bool {
    for &stmt_id in stmts {
        let node = ast.stmt(stmt_id);
        if span_contains(node.span, hole) {
            match &node.value.kind {
                StmtKind::Binding(b) => {
                    if let Some(v) = b.value
                        && span_contains(ast.expr(v).span, hole)
                    {
                        collect_locals_in_expr(hir, ast, v, hole, out);
                    } else if let Some(fb) = b.fallback
                        && span_contains(ast.expr(fb).span, hole)
                    {
                        collect_locals_in_expr(hir, ast, fb, hole, out);
                    }
                }
                StmtKind::Expr(e) => {
                    collect_locals_in_expr(hir, ast, *e, hole, out);
                }
                StmtKind::Defer { body, .. } => {
                    collect_locals_in_expr(hir, ast, *body, hole, out);
                }
                StmtKind::With(handlers) => {
                    for h in handlers {
                        if span_contains(ast.expr(h.value).span, hole) {
                            collect_locals_in_expr(hir, ast, h.value, hole, out);
                            break;
                        }
                    }
                }
                StmtKind::WithCall { call, .. } => {
                    if span_contains(ast.expr(*call).span, hole) {
                        collect_locals_in_expr(hir, ast, *call, hole, out);
                    }
                }
                StmtKind::Function(fun) => {
                    for p in &fun.signature.params {
                        if let Some(pat) = p.pattern {
                            collect_pattern_defs(hir, ast, pat, out);
                        } else if let Some(name) = &p.name
                            && let Some(id) = hir.resolve(name.span).and_then(|r| r.definition())
                        {
                            out.push(id);
                        }
                    }
                    if let Some(body) = fun.body
                        && span_contains(ast.expr(body).span, hole)
                    {
                        collect_locals_in_expr(hir, ast, body, hole, out);
                    } else {
                        collect_locals_in_stmts(hir, ast, &fun.helpers, hole, out);
                    }
                }
                StmtKind::Sub { items, .. } => {
                    collect_locals_in_stmts(hir, ast, items, hole, out);
                }
                _ => {}
            }
            return true;
        }
        // Preceding sibling statement in the same block/scope.
        if node.span.end <= hole.start {
            match &node.value.kind {
                StmtKind::Binding(b) => collect_pattern_defs(hir, ast, b.pattern, out),
                StmtKind::WithCall {
                    binding: Some(pat), ..
                } => collect_pattern_defs(hir, ast, *pat, out),
                _ => {}
            }
        }
    }
    false
}

fn collect_locals_in_expr(
    hir: &Program,
    ast: &Ast,
    expr_id: ExprId,
    hole: Span,
    out: &mut Vec<DefinitionId>,
) {
    let node = ast.expr(expr_id);
    if !span_contains(node.span, hole) {
        return;
    }
    match &node.value {
        Expr::Block {
            statements,
            helpers,
        } => {
            if !collect_locals_in_stmts(hir, ast, statements, hole, out) {
                collect_locals_in_stmts(hir, ast, helpers, hole, out);
            }
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            if span_contains(ast.expr(*yes).span, hole) {
                collect_cond_defs(hir, ast, condition, out);
                collect_locals_in_expr(hir, ast, *yes, hole, out);
            } else if let Some(no_e) = no
                && span_contains(ast.expr(*no_e).span, hole)
            {
                collect_locals_in_expr(hir, ast, *no_e, hole, out);
            } else {
                for item in &condition.items {
                    match item {
                        ConditionItem::Expr(e) if span_contains(ast.expr(*e).span, hole) => {
                            collect_locals_in_expr(hir, ast, *e, hole, out);
                            break;
                        }
                        ConditionItem::Let { pattern, value, .. } => {
                            if span_contains(ast.expr(*value).span, hole) {
                                collect_locals_in_expr(hir, ast, *value, hole, out);
                                break;
                            }
                            collect_pattern_defs(hir, ast, *pattern, out);
                        }
                        _ => {}
                    }
                }
            }
        }
        Expr::Match { value, arms, .. } => {
            if span_contains(ast.expr(*value).span, hole) {
                collect_locals_in_expr(hir, ast, *value, hole, out);
                return;
            }
            collect_locals_in_match_arms(hir, ast, arms, hole, out);
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                match arm {
                    GuardArm::Cond { condition, body } => {
                        if span_contains(ast.expr(*body).span, hole) {
                            collect_cond_defs(hir, ast, condition, out);
                            collect_locals_in_expr(hir, ast, *body, hole, out);
                            return;
                        }
                    }
                    GuardArm::Wildcard(body) if span_contains(ast.expr(*body).span, hole) => {
                        collect_locals_in_expr(hir, ast, *body, hole, out);
                        return;
                    }
                    _ => {}
                }
            }
        }
        Expr::Per {
            source,
            pattern,
            state,
            body,
            exit,
            ..
        } => {
            if span_contains(ast.expr(*source).span, hole) {
                collect_locals_in_expr(hir, ast, *source, hole, out);
            } else if let Some(st) = state
                && span_contains(ast.expr(st.value).span, hole)
            {
                collect_locals_in_expr(hir, ast, st.value, hole, out);
            } else if span_contains(ast.expr(*body).span, hole) {
                collect_pattern_defs(hir, ast, *pattern, out);
                if let Some(st) = state {
                    collect_pattern_defs(hir, ast, st.pattern, out);
                }
                collect_locals_in_expr(hir, ast, *body, hole, out);
            } else if let Some(ex) = exit
                && span_contains(ast.expr(*ex).span, hole)
            {
                if let Some(st) = state {
                    collect_pattern_defs(hir, ast, st.pattern, out);
                }
                collect_locals_in_expr(hir, ast, *ex, hole, out);
            }
        }
        Expr::Loop {
            inits, body, exit, ..
        } => {
            for init in inits {
                if span_contains(ast.expr(init.value).span, hole) {
                    collect_locals_in_expr(hir, ast, init.value, hole, out);
                    return;
                }
            }
            for init in inits {
                collect_pattern_defs(hir, ast, init.pattern, out);
            }
            if span_contains(ast.expr(*body).span, hole) {
                collect_locals_in_expr(hir, ast, *body, hole, out);
            } else if let Some(ex) = exit
                && span_contains(ast.expr(*ex).span, hole)
            {
                collect_locals_in_expr(hir, ast, *ex, hole, out);
            }
        }
        Expr::Closure { params, body, .. } => {
            for p in params {
                if let Some(pat) = p.pattern {
                    collect_pattern_defs(hir, ast, pat, out);
                } else if let Some(name) = &p.name
                    && let Some(id) = hir.resolve(name.span).and_then(|r| r.definition())
                {
                    out.push(id);
                }
            }
            collect_locals_in_expr(hir, ast, *body, hole, out);
        }
        Expr::Derive {
            base, draft, body, ..
        } => {
            if span_contains(ast.expr(*base).span, hole) {
                collect_locals_in_expr(hir, ast, *base, hole, out);
            } else {
                if let Some(id) = hir.resolve(draft.span).and_then(|r| r.definition()) {
                    out.push(id);
                }
                collect_locals_in_expr(hir, ast, *body, hole, out);
            }
        }
        Expr::Call { callee, args, .. } => {
            if span_contains(ast.expr(*callee).span, hole) {
                collect_locals_in_expr(hir, ast, *callee, hole, out);
            } else {
                for a in args {
                    if span_contains(ast.expr(a.value).span, hole) {
                        collect_locals_in_expr(hir, ast, a.value, hole, out);
                        break;
                    }
                }
            }
        }
        Expr::Wrap { args, .. } => {
            for a in args {
                if span_contains(ast.expr(a.value).span, hole) {
                    collect_locals_in_expr(hir, ast, a.value, hole, out);
                    break;
                }
            }
        }
        Expr::DynamicMember { member, args, .. } => {
            if span_contains(ast.expr(*member).span, hole) {
                collect_locals_in_expr(hir, ast, *member, hole, out);
            } else if let Some(args) = args {
                for a in args {
                    if span_contains(ast.expr(a.value).span, hole) {
                        collect_locals_in_expr(hir, ast, a.value, hole, out);
                        break;
                    }
                }
            }
        }
        Expr::Pipeline { value, target, .. } => {
            if span_contains(ast.expr(*value).span, hole) {
                collect_locals_in_expr(hir, ast, *value, hole, out);
            } else if span_contains(ast.expr(*target).span, hole) {
                collect_locals_in_expr(hir, ast, *target, hole, out);
            }
        }
        Expr::Binary { left, right, .. } => {
            if span_contains(ast.expr(*left).span, hole) {
                collect_locals_in_expr(hir, ast, *left, hole, out);
            } else if span_contains(ast.expr(*right).span, hole) {
                collect_locals_in_expr(hir, ast, *right, hole, out);
            }
        }
        Expr::Unary { value, .. }
        | Expr::Cast { value, .. }
        | Expr::Meta(value)
        | Expr::Member { base: value, .. }
        | Expr::Raw { base: value, .. } => {
            collect_locals_in_expr(hir, ast, *value, hole, out);
        }
        Expr::Transfer {
            value: Some(value), ..
        } => {
            collect_locals_in_expr(hir, ast, *value, hole, out);
        }
        Expr::Index { base, index, .. } => {
            if span_contains(ast.expr(*base).span, hole) {
                collect_locals_in_expr(hir, ast, *base, hole, out);
            } else if span_contains(ast.expr(*index).span, hole) {
                collect_locals_in_expr(hir, ast, *index, hole, out);
            }
        }
        Expr::In { value, target, .. } => {
            if span_contains(ast.expr(*value).span, hole) {
                collect_locals_in_expr(hir, ast, *value, hole, out);
            } else {
                match target {
                    lang_syntax::syntax::InTarget::Expr(e)
                        if span_contains(ast.expr(*e).span, hole) =>
                    {
                        collect_locals_in_expr(hir, ast, *e, hole, out);
                    }
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        for &e in start.iter().chain(end) {
                            if span_contains(ast.expr(e).span, hole) {
                                collect_locals_in_expr(hir, ast, e, hole, out);
                                break;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        Expr::Range { start, end, .. } => {
            for &e in start.iter().chain(end) {
                if span_contains(ast.expr(e).span, hole) {
                    collect_locals_in_expr(hir, ast, e, hole, out);
                    break;
                }
            }
        }
        Expr::Interpolated(parts) => {
            for part in parts {
                if let lang_syntax::syntax::StringPart::Interpolation(e) = part
                    && span_contains(ast.expr(*e).span, hole)
                {
                    collect_locals_in_expr(hir, ast, *e, hole, out);
                    break;
                }
            }
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &e in items {
                if span_contains(ast.expr(e).span, hole) {
                    collect_locals_in_expr(hir, ast, e, hole, out);
                    break;
                }
            }
        }
        Expr::Record { fields, spread, .. } => {
            for f in fields {
                if let Some(v) = f.explicit_value()
                    && span_contains(ast.expr(v).span, hole)
                {
                    collect_locals_in_expr(hir, ast, v, hole, out);
                    return;
                }
            }
            if let Some(s) = spread
                && span_contains(ast.expr(*s).span, hole)
            {
                collect_locals_in_expr(hir, ast, *s, hole, out);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                if span_contains(ast.expr(k).span, hole) {
                    collect_locals_in_expr(hir, ast, k, hole, out);
                    return;
                }
                if span_contains(ast.expr(v).span, hole) {
                    collect_locals_in_expr(hir, ast, v, hole, out);
                    return;
                }
            }
        }
        Expr::ArrayComp {
            source,
            pattern,
            body,
            ..
        } => {
            if span_contains(ast.expr(*source).span, hole) {
                collect_locals_in_expr(hir, ast, *source, hole, out);
            } else if span_contains(ast.expr(*body).span, hole) {
                collect_pattern_defs(hir, ast, *pattern, out);
                collect_locals_in_expr(hir, ast, *body, hole, out);
            }
        }
        Expr::MapComp {
            source,
            pattern,
            key,
            value,
            ..
        } => {
            if span_contains(ast.expr(*source).span, hole) {
                collect_locals_in_expr(hir, ast, *source, hole, out);
            } else {
                collect_pattern_defs(hir, ast, *pattern, out);
                if span_contains(ast.expr(*key).span, hole) {
                    collect_locals_in_expr(hir, ast, *key, hole, out);
                } else if span_contains(ast.expr(*value).span, hole) {
                    collect_locals_in_expr(hir, ast, *value, hole, out);
                }
            }
        }
        Expr::RecurJump { args } => {
            for a in args {
                if span_contains(ast.expr(a.value).span, hole) {
                    collect_locals_in_expr(hir, ast, a.value, hole, out);
                    break;
                }
            }
        }
        Expr::TailJump { args, .. } => {
            for a in args {
                if span_contains(ast.expr(a.value).span, hole) {
                    collect_locals_in_expr(hir, ast, a.value, hole, out);
                    break;
                }
            }
        }
        _ => {}
    }
}

fn collect_locals_in_match_arms(
    hir: &Program,
    ast: &Ast,
    arms: &[MatchArm],
    hole: Span,
    out: &mut Vec<DefinitionId>,
) {
    for arm in arms {
        match arm {
            MatchArm::Case {
                pattern,
                guard,
                body,
            } => {
                if span_contains(ast.expr(*body).span, hole) {
                    collect_pattern_defs(hir, ast, *pattern, out);
                    if let Some(g) = guard {
                        collect_cond_defs(hir, ast, g, out);
                    }
                    collect_locals_in_expr(hir, ast, *body, hole, out);
                    return;
                }
                if let Some(g) = guard
                    && span_contains(g.span, hole)
                {
                    collect_pattern_defs(hir, ast, *pattern, out);
                    for item in &g.items {
                        match item {
                            ConditionItem::Expr(e) if span_contains(ast.expr(*e).span, hole) => {
                                collect_locals_in_expr(hir, ast, *e, hole, out);
                                return;
                            }
                            ConditionItem::Let { pattern, value, .. } => {
                                if span_contains(ast.expr(*value).span, hole) {
                                    collect_locals_in_expr(hir, ast, *value, hole, out);
                                    return;
                                }
                                collect_pattern_defs(hir, ast, *pattern, out);
                            }
                            _ => {}
                        }
                    }
                    return;
                }
            }
            MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Each {
                pattern,
                items: nested,
                span,
                ..
            }) if span_contains(*span, hole) => {
                collect_pattern_defs(hir, ast, *pattern, out);
                collect_locals_in_match_arms(hir, ast, nested, hole, out);
                return;
            }
            MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Select {
                yes,
                no,
                span,
                ..
            }) if span_contains(*span, hole) => {
                collect_locals_in_match_arms(hir, ast, yes, hole, out);
                collect_locals_in_match_arms(hir, ast, no, hole, out);
                return;
            }
            _ => {}
        }
    }
}

fn collect_refinement_atoms(ty: &Ty, out: &mut Vec<Atom>) {
    if let Ty::Refined(base, refs) = ty {
        collect_refinement_atoms(base, out);
        for r in refs {
            match r {
                crate::TypeRefinement::IntRange { lo, hi, .. }
                | crate::TypeRefinement::ArrayLen { lo, hi, .. } => {
                    for b in lo.iter().chain(hi) {
                        collect_bound_atoms(b, out);
                    }
                }
                crate::TypeRefinement::SingletonExpr(b) => {
                    collect_bound_atoms(b, out);
                }
                crate::TypeRefinement::Pred(pred) => {
                    pred.any_atom(&mut |a| {
                        if let crate::RefinementAtom::Bound(b) = a {
                            collect_bound_atoms(b, out);
                        }
                        false
                    });
                }
                _ => {}
            }
        }
    }
}

fn collect_bound_atoms(bound: &crate::BoundExpr, out: &mut Vec<Atom>) {
    let atom = match bound {
        crate::BoundExpr::Place(p, _) => Some(Atom::Val(p.clone())),
        crate::BoundExpr::Len(p, _) => Some(Atom::Len(p.clone())),
        crate::BoundExpr::EntryVal(p, _) => Some(Atom::EntryVal(p.clone())),
        crate::BoundExpr::EntryLen(p, _) => Some(Atom::EntryLen(p.clone())),
        crate::BoundExpr::Const(_)
        | crate::BoundExpr::SelfField(..)
        | crate::BoundExpr::SelfFieldLen(..)
        | crate::BoundExpr::Expr(..) => None,
    };
    if let Some(a) = atom
        && !out.contains(&a)
    {
        out.push(a);
    }
}

impl Checker<'_> {
    pub(crate) fn record_hole_probe(
        &mut self,
        env: &Env,
        span: Span,
        expected: Option<&Ty>,
        check_tail: bool,
    ) {
        self.error(
            lang_source::diag::Code::E0360,
            span,
            "unfinished expression hole",
        );
        if env.flags.shadow {
            return;
        }
        let raw_expected = expected
            .or_else(|| {
                if check_tail {
                    env.fn_ctx.expected_return.as_ref()
                } else {
                    None
                }
            })
            .map(|ty| self.normalize(ty))
            .filter(|ty| !matches!(ty, Ty::Unknown | Ty::Infer(_)));

        let mut exit_obligations = Vec::new();
        if check_tail {
            let ast = self.ast(env.ctx.file);
            let src = self.hir.file(env.ctx.file).source_text();
            for wp in &env.fn_ctx.exit_where_proofs {
                let wp_span = wp.span(ast);
                if let Some(snippet) = src.get(wp_span.start..wp_span.end) {
                    let compact: String = snippet.split_whitespace().collect::<Vec<_>>().join(" ");
                    if !compact.is_empty() {
                        exit_obligations.push(compact);
                    }
                }
            }
        }

        let lexical_defs = self.collect_hole_lexical_locals(env, span);
        let mut seed_atoms = Vec::new();
        if let Some(ref exp_ty) = raw_expected {
            collect_refinement_atoms(exp_ty, &mut seed_atoms);
        }

        const MAX_LOCALS: usize = 12;
        let mut seen_names = HashSet::new();
        let mut all_locals: Vec<(DefinitionId, String, Ty)> = Vec::new();
        // Walk innermost-first so shadowed outer names are suppressed cleanly.
        for id in lexical_defs.into_iter().rev() {
            let name = self.hir.definition(id).name.value.clone();
            if name.is_empty() || name == "_" || !seen_names.insert(name.clone()) {
                continue;
            }
            let Some(ty) = self.bindings.get(&id).cloned() else {
                continue;
            };
            let norm = self.normalize(&ty);
            if matches!(norm, Ty::Unknown | Ty::Infer(_)) {
                continue;
            }
            all_locals.push((id, name, norm));
        }
        all_locals.reverse();

        for (id, _, ty) in &all_locals {
            match ty.erased_base() {
                Ty::Int => {
                    let a = Atom::Val(Place::local(*id));
                    if !seed_atoms.contains(&a) {
                        seed_atoms.push(a);
                    }
                }
                Ty::Array(_) | Ty::Map(..) | Ty::Set(_) | Ty::Str | Ty::Bytes => {
                    let a = Atom::Len(Place::local(*id));
                    if !seed_atoms.contains(&a) {
                        seed_atoms.push(a);
                    }
                }
                _ => {}
            }
        }

        let dbm = &env.flow.refinements.dbm;
        let unreachable = dbm.unsat;
        let known_facts = if unreachable {
            Vec::new()
        } else {
            dbm.facts_for_atoms(&seed_atoms, |a| self.format_dbm_atom(a), 8)
        };

        let total_locals = all_locals.len();
        let hidden_locals = total_locals.saturating_sub(MAX_LOCALS);
        let locals: Vec<(String, Ty)> = all_locals
            .into_iter()
            .skip(hidden_locals)
            .map(|(_, name, ty)| (name, ty))
            .collect();

        let mut enclosing_effects = Vec::new();
        let mut enclosing_forbids = Vec::new();
        if let Some(fn_id) = env.fn_ctx.current_fn
            && let Some(callable) = self.callables.get(&fn_id)
        {
            if callable.open_effects {
                enclosing_effects.push("@..".to_owned());
            }
            for eff in &callable.effects {
                let short = eff.rsplit("::").next().unwrap_or(eff);
                enclosing_effects.push(format!("@{short}"));
            }
            for &ev in &callable.effect_vars {
                enclosing_effects.push(format!("@{}", self.hir.definition(ev).name.value));
            }
            if callable.forbid_all_effects {
                enclosing_forbids.push("all".to_owned());
            }
            for fb in &callable.forbid_behaviors {
                enclosing_forbids.push(fb.as_str().to_owned());
            }
            for fe in &callable.forbid_effects {
                let short = fe.rsplit("::").next().unwrap_or(fe);
                enclosing_forbids.push(short.to_owned());
            }
        }

        self.hole_infos.insert(
            span,
            HoleTypeInfo {
                expected: raw_expected,
                exit_obligations,
                known_facts,
                unreachable,
                locals,
                hidden_locals,
                enclosing_effects,
                enclosing_forbids,
            },
        );
    }

    fn collect_hole_lexical_locals(&self, env: &Env, hole: Span) -> Vec<DefinitionId> {
        let mut out = Vec::new();
        let file_id: FileId = env.ctx.file;
        let ast = self.ast(file_id);
        if let Some(fn_id) = env.fn_ctx.current_fn
            && let Some(stmt_id) = self.hir.definition(fn_id).stmt
            && self.hir.definition(fn_id).name.span.file == file_id
        {
            collect_locals_in_stmts(self.hir, ast, &[stmt_id], hole, &mut out);
        } else {
            collect_locals_in_stmts(self.hir, ast, &ast.items, hole, &mut out);
        }
        out
    }
}
