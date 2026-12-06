use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{
    Condition, Expr, ExprId, Member, Mode, Pattern, PatternId, StmtId, StmtKind,
};
use num_traits::ToPrimitive;

use super::{
    NarrowDrop, NarrowDropCause, Ty, Value,
    check::{Checker, Env},
    dbm::{Atom, Dbm, FloatConstraint, KeyConst, Place},
    proofs::{CallReturnProof, LinExpr, ReturnAtom},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Fact {
    pub(super) depth: usize,
    pub(super) is_none: bool,
    pub(super) invalidated: Option<(Code, Span)>,
}

#[derive(Clone, Default)]
pub(super) struct Refinements {
    pub(super) options: HashMap<Place, Fact>,
    pub(super) dbm: Dbm,
    pub(super) call_proofs: HashMap<ExprId, Vec<CallReturnProof>>,
}

impl Checker<'_> {
    pub(super) fn place(&self, env: &Env, expr: ExprId) -> Option<Place> {
        let ast = self.ast(env.file);
        let node = ast.expr(expr);
        match &node.value {
            Expr::Path(path) => {
                let root = self.resolve(path.span)?;
                if self.hir.definition(root).kind == lang_hir::DefinitionKind::Type {
                    return None;
                }
                Some(Place {
                    root,
                    path: Vec::new(),
                })
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let mut place = self.place(env, *base)?;
                let suffix = match member {
                    Member::Name(name) | Member::Index(name) => name.value.clone(),
                    Member::Computed(expr) => {
                        match self.static_values.get(&ast.expr(*expr).span)? {
                            Value::Int(v) => v.to_string(),
                            Value::Str(v) => v.clone(),
                            _ => return None,
                        }
                    }
                };
                place.path.push(suffix);
                Some(place)
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                let mut place = self.place(env, *base)?;
                let Expr::Literal(value) = &ast.expr(*index).value else {
                    return None;
                };
                let key = match super::literal(value).ok()? {
                    Value::Int(v) => v.to_string(),
                    Value::Str(v) => v,
                    _ => return None,
                };
                place.path.push(key);
                Some(place)
            }
            Expr::Raw(base) => {
                let mut place = self.resolve_place(env, *base)?;
                place.path.push("#inner".to_owned());
                Some(place)
            }
            _ => None,
        }
    }

    pub(super) fn resolve_place(&self, env: &Env, expr: ExprId) -> Option<Place> {
        match &self.ast(env.file).expr(expr).value {
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.resolve_place(env, *value)
            }
            _ => self.place(env, expr),
        }
    }

    pub(super) fn resolve_local(&self, env: &Env, expr: ExprId) -> Option<DefinitionId> {
        match &self.ast(env.file).expr(expr).value {
            Expr::Path(path) => self.resolve(path.span),
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.resolve_local(env, *value)
            }
            _ => None,
        }
    }

    pub(super) fn apply_refinement(&mut self, env: &Env, expr: ExprId, mut ty: Ty) -> Ty {
        let span = self.ast(env.file).expr(expr).span;
        self.narrow_errors.remove(&span);
        self.narrowings.remove(&span);
        if env.unrefined == Some(span) {
            return ty;
        }
        if let Some(place) = self.place(env, expr)
            && let Some(fact) = env.refinements.options.get(&place)
        {
            if let Some((code, cause_span)) = fact.invalidated {
                self.narrow_errors.insert(span, (code, cause_span));
            } else if fact.depth > 0 {
                for _ in 0..fact.depth {
                    if let Some(inner) = ty.as_option(self.hir) {
                        ty = inner.clone();
                    } else {
                        return ty;
                    }
                }
                self.narrowings.insert(span, fact.depth);
            }
        }
        ty
    }

    pub(super) fn is_known_none(&self, env: &Env, expr: ExprId) -> bool {
        self.place(env, expr).is_some_and(|place| {
            env.refinements
                .options
                .get(&place)
                .is_some_and(|fact| fact.invalidated.is_none() && fact.is_none)
        })
    }

    pub(super) fn assumption_item(
        &mut self,
        env: &mut Env,
        item: &lang_syntax::syntax::ConditionItem,
        truth: bool,
    ) {
        match item {
            lang_syntax::syntax::ConditionItem::Expr(expr) => self.relate(env, *expr, truth),
            lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                if truth {
                    self.seed_pattern_proofs(env, *pattern, *value);
                } else {
                    self.negate_pattern_proofs(env, *pattern, *value);
                }
                if let Some(coll_place) = self.pop_callee_collection_place(env, *value) {
                    let is_none_branch = match &self.ast(env.file).pattern(*pattern).value {
                        Pattern::Constructor(path, _) => {
                            let tag = path.segments.last().map(|s| s.name.value.as_str());
                            (truth && tag == Some("None")) || (!truth && tag == Some("Some"))
                        }
                        _ => false,
                    };
                    if is_none_branch {
                        env.refinements
                            .dbm
                            .add_eq(Atom::Len(coll_place), Atom::Zero, 0);
                    }
                }
            }
        }
    }

    pub(super) fn assumption(&mut self, env: &mut Env, condition: &Condition, truth: bool) {
        if truth {
            for item in &condition.items {
                self.assumption_item(env, item, true);
            }
        } else if let [single] = condition.items.as_slice() {
            self.assumption_item(env, single, false);
        }
    }

    pub(super) fn project_out_chain_defs(
        &self,
        refinements: &mut Refinements,
        defs: &HashSet<DefinitionId>,
    ) {
        if defs.is_empty() {
            return;
        }
        refinements.options.retain(|p, _| !defs.contains(&p.root));
        refinements.dbm.project_out(|atom| match atom {
            Atom::Val(p) | Atom::Len(p) | Atom::EntryVal(p) | Atom::EntryLen(p) => {
                defs.contains(&p.root)
            }
            _ => false,
        });
    }

    pub(super) fn collect_pattern_def_ids(
        &self,
        file: lang_source::span::FileId,
        pattern: PatternId,
        out: &mut HashSet<DefinitionId>,
    ) {
        let ast = self.ast(file);
        match &ast.pattern(pattern).value {
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    out.insert(id);
                }
            }
            Pattern::Rest(Some(name)) => {
                if let Some(id) = self.resolve(name.span) {
                    out.insert(id);
                }
            }
            Pattern::RangeBind { lo, hi, .. } => {
                if let Some(id) = self.resolve(lo.span) {
                    out.insert(id);
                }
                if let Some(id) = self.resolve(hi.span) {
                    out.insert(id);
                }
            }
            Pattern::Tuple(items) | Pattern::Or(items) | Pattern::Wrap(_, items) => {
                for &item in items {
                    self.collect_pattern_def_ids(file, item, out);
                }
            }
            Pattern::Slice { elements, .. } => {
                for &item in elements {
                    self.collect_pattern_def_ids(file, item, out);
                }
            }
            Pattern::Constructor(_, Some(items)) => {
                for &item in items {
                    self.collect_pattern_def_ids(file, item, out);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    if let Some(pat) = field.pattern {
                        self.collect_pattern_def_ids(file, pat, out);
                    } else if let Some(id) = self.resolve(field.name.span) {
                        out.insert(id);
                    }
                }
            }
            Pattern::Typed { pattern, .. }
            | Pattern::Subset {
                binding: pattern, ..
            } => {
                self.collect_pattern_def_ids(file, *pattern, out);
            }
            Pattern::Wildcard
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Rest(None)
            | Pattern::Constructor(_, None)
            | Pattern::Type(_)
            | Pattern::TypeBinding(_) => {}
        }
    }

    pub(super) fn pop_callee_collection_place(
        &self,
        env: &Env,
        expr: ExprId,
    ) -> Option<super::dbm::Place> {
        let ast = self.ast(env.file);
        let (callee_id, target_expr) = match &ast.expr(expr).value {
            Expr::Call { callee, args } => {
                let first = args.first()?;
                (*callee, first.value)
            }
            Expr::Pipeline { value, target, .. } => {
                let callee = match &ast.expr(*target).value {
                    Expr::Call { callee, .. } => *callee,
                    _ => *target,
                };
                (callee, *value)
            }
            _ => return None,
        };
        let Expr::Path(callee_path) = &ast.expr(callee_id).value else {
            return None;
        };
        let def_id = self.resolve(callee_path.span)?;
        let name = self.hir.definition(def_id).name.value.as_str();
        if matches!(
            (self.hir.primitive_module(def_id), name),
            (Some("Array"), "pop" | "pop_front") | (Some("Map"), "pop_entry")
        ) || self.is_array_stdlib_callee(def_id, "pop")
            || self.is_array_stdlib_callee(def_id, "pop_front")
            || self.is_map_stdlib_callee(def_id, "pop_entry")
        {
            self.resolve_place(env, target_expr)
        } else {
            None
        }
    }

    pub(super) fn relate(&mut self, env: &mut Env, test: ExprId, truth: bool) {
        self.relate_option(env, test, truth);
        self.relate_proofs(env, test, truth);
    }

    fn relate_option(&mut self, env: &mut Env, test: ExprId, truth: bool) {
        let ast = self.ast(env.file);
        let node = ast.expr(test);
        match &node.value {
            Expr::Unary { op, value } if op.value == "!" => {
                self.relate_option(env, *value, !truth);
            }
            Expr::Binary { op, left, right }
                if op.value == "&&" && truth || op.value == "||" && !truth =>
            {
                self.relate_option(env, *left, truth);
                self.relate_option(env, *right, truth);
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "==" | "!=") => {
                let compared = if self.is_none(env, *left) {
                    *right
                } else if self.is_none(env, *right) {
                    *left
                } else {
                    return;
                };
                let span = ast.expr(compared).span;
                if self
                    .types
                    .get(&span)
                    .is_some_and(|ty| ty.is_option(self.hir))
                    && let Some(place) = self.place(env, compared)
                {
                    let non_none =
                        matches!((op.value.as_str(), truth), ("==", false) | ("!=", true));
                    if non_none {
                        if env
                            .refinements
                            .options
                            .get(&place)
                            .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                        {
                            env.refinements.dbm.unsat = true;
                        }
                        let depth = env
                            .refinements
                            .options
                            .get(&place)
                            .filter(|f| f.invalidated.is_none())
                            .map_or(1, |f| f.depth + 1);
                        env.refinements.options.insert(
                            place,
                            Fact {
                                depth,
                                is_none: false,
                                invalidated: None,
                            },
                        );
                    } else {
                        if env
                            .refinements
                            .options
                            .get(&place)
                            .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                        {
                            env.refinements.dbm.unsat = true;
                        }
                        let depth = env
                            .refinements
                            .options
                            .get(&place)
                            .filter(|f| f.invalidated.is_none())
                            .map_or(0, |f| f.depth);
                        env.refinements.options.insert(
                            place,
                            Fact {
                                depth,
                                is_none: true,
                                invalidated: None,
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }

    // -------------------------------------------------------------------------
    // DBM-Powered Symbolic Proof Engine
    // -------------------------------------------------------------------------

    pub(super) fn static_constant_value(&self, id: DefinitionId) -> Option<&Value> {
        let def = self.hir.definition(id);
        let stmt = def.stmt?;
        let ast = self.ast(def.name.span.file);
        match &ast.stmt(stmt).value.kind {
            StmtKind::Binding {
                value: Some(expr), ..
            } => {
                let span = ast.expr(*expr).span;
                return self.static_values.get(&span);
            }
            StmtKind::Resource(decl) => {
                return self.static_values.get(&decl.path_span);
            }
            _ => {}
        }
        None
    }

    pub(super) fn const_int(&self, env: &Env, expr: ExprId) -> Option<i128> {
        self.const_int_in_dbm(env, &env.refinements.dbm, expr)
    }

    pub(super) fn const_int_in_dbm(&self, env: &Env, dbm: &Dbm, expr: ExprId) -> Option<i128> {
        let ast = self.ast(env.file);
        if let Some(n) = self.literal_integer(env, expr) {
            return n.to_i128();
        }
        let span = ast.expr(expr).span;
        if let Some(Value::Int(n)) = self.static_values.get(&span) {
            return n.to_i128();
        }
        if let Some(place) = self.resolve_place(env, expr) {
            if let Some(c) = dbm.exact(&Atom::Val(place.clone())) {
                return Some(c);
            }
            if place.path.is_empty()
                && let Some(Value::Int(n)) = self.static_constant_value(place.root)
            {
                return n.to_i128();
            }
        }
        None
    }

    pub(super) fn is_int_expr(&self, env: &Env, expr: ExprId) -> bool {
        let ast = self.ast(env.file);
        let span = ast.expr(expr).span;
        if let Some(ty) = self.types.get(&span) {
            let base = self.normalize(ty).erased_base();
            if !matches!(base, Ty::Unknown | Ty::Infer(_)) {
                return matches!(base, Ty::Int);
            }
        }
        // During pre-typecheck loop abstract interpretation, structurally verify integer type
        // (never treat `f64`, `str`, or unresolved expressions as `int`).
        match &ast.expr(expr).value {
            Expr::Literal(lit) => matches!(super::literal(lit), Ok(Value::Int(_))),
            Expr::Path(path) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.file, expr) {
                    if intr == Intrinsic::ProofLen {
                        return true;
                    }
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                    {
                        return self.is_int_expr(env, *arg);
                    }
                }
                self.resolve(path.span)
                    .and_then(|id| self.bindings.get(&id))
                    .is_some_and(|ty| matches!(self.normalize(ty).erased_base(), Ty::Int))
            }
            Expr::Call { callee, .. } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                {
                    if matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    ) {
                        return true;
                    }
                    return self.callables.get(&id).is_some_and(|sig| {
                        matches!(self.normalize(&sig.result).erased_base(), Ty::Int)
                    });
                }
                false
            }
            Expr::Unary { op, value } if op.value == "-" => self.is_int_expr(env, *value),
            Expr::Binary { op, left, right }
                if matches!(op.value.as_str(), "+" | "-" | "*" | "/" | "%") =>
            {
                self.is_int_expr(env, *left) && self.is_int_expr(env, *right)
            }
            _ => false,
        }
    }

    pub(super) fn key_expr_to_atom(&self, env: &Env, dbm: &mut Dbm, expr: ExprId) -> Option<Atom> {
        let ast = self.ast(env.file);
        if let Some(p) = self.resolve_place(env, expr) {
            return Some(Atom::Val(p));
        }
        let span = ast.expr(expr).span;
        if let Some(val) = self.static_values.get(&span) {
            match val {
                Value::Int(n) => return n.to_i128().map(|c| Atom::KeyConst(KeyConst::Int(c))),
                Value::F64(bits) => return Some(Atom::KeyConst(KeyConst::F64(*bits))),
                Value::Str(s) => return Some(Atom::KeyConst(KeyConst::Str(s.clone()))),
                Value::Bool(b) => return Some(Atom::KeyConst(KeyConst::Bool(*b))),
                Value::Bytes(b) => return Some(Atom::KeyConst(KeyConst::Bytes(b.clone()))),
                Value::Unit => return Some(Atom::KeyConst(KeyConst::Unit)),
                _ => {}
            }
        }
        match &ast.expr(expr).value {
            Expr::Unit => return Some(Atom::KeyConst(KeyConst::Unit)),
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Int(n) => return n.to_i128().map(|c| Atom::KeyConst(KeyConst::Int(c))),
                Value::F64(bits) => return Some(Atom::KeyConst(KeyConst::F64(bits))),
                Value::Str(s) => return Some(Atom::KeyConst(KeyConst::Str(s))),
                Value::Bool(b) => return Some(Atom::KeyConst(KeyConst::Bool(b))),
                Value::Bytes(b) => return Some(Atom::KeyConst(KeyConst::Bytes(b))),
                _ => return None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                match self.key_expr_to_atom(env, dbm, *value) {
                    Some(Atom::KeyConst(KeyConst::Int(c))) => {
                        return c.checked_neg().map(|nc| Atom::KeyConst(KeyConst::Int(nc)));
                    }
                    Some(Atom::KeyConst(KeyConst::F64(bits))) => {
                        return Some(Atom::KeyConst(KeyConst::F64(
                            (-f64::from_bits(bits)).to_bits(),
                        )));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        if self.is_int_expr(env, expr) {
            if let Some(c) = self.const_int_in_dbm(env, dbm, expr) {
                return Some(Atom::KeyConst(KeyConst::Int(c)));
            }
            return Some(self.expr_to_atom(env, dbm, expr));
        }
        None
    }

    pub(super) fn ty_contains_f64(&self, env: &Env, ty: &Ty) -> bool {
        let mut seen = HashSet::new();
        self.ty_contains_f64_rec(env, ty, &mut seen)
    }

    fn ty_contains_f64_rec(&self, env: &Env, ty: &Ty, seen: &mut HashSet<DefinitionId>) -> bool {
        match self.normalize(ty) {
            Ty::F64 => true,
            Ty::Param(id) => env
                .domains
                .get(&id)
                .is_none_or(|dom| dom.iter().any(|t| self.ty_contains_f64_rec(env, t, seen))),
            Ty::Tuple(items) => items
                .iter()
                .any(|m| self.ty_contains_f64_rec(env, &m.ty, seen)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|m| self.ty_contains_f64_rec(env, &m.ty, seen)),
            Ty::Array(item) => self.ty_contains_f64_rec(env, &item.ty, seen),
            Ty::Map(k, v) => {
                self.ty_contains_f64_rec(env, &k, seen)
                    || self.ty_contains_f64_rec(env, &v.ty, seen)
            }
            Ty::Draft(inner) => self.ty_contains_f64_rec(env, &inner, seen),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let res = adt.arguments.iter().any(|arg| match arg {
                    super::GenericValue::Type(t) => self.ty_contains_f64_rec(env, t, seen),
                    _ => false,
                }) || self
                    .nominal_layouts
                    .get(&adt.definition)
                    .is_some_and(|rep| self.ty_contains_f64_rec(env, rep, seen));
                seen.remove(&adt.definition);
                res
            }
            _ => false,
        }
    }

    fn container_key_contains_f64(&self, env: &Env, container_expr: ExprId) -> bool {
        let span = self.ast(env.file).expr(container_expr).span;
        let ty = self.types.get(&span).cloned().or_else(|| {
            self.resolve_local(env, container_expr)
                .and_then(|id| self.bindings.get(&id).cloned())
        });
        let Some(ty) = ty else {
            return true;
        };
        let mut norm = self.normalize(&ty);
        if let Ty::Draft(inner) = norm {
            norm = self.normalize(&inner);
        }
        if let Some(elem) = norm.as_set(self.hir) {
            return self.ty_contains_f64(env, elem);
        }
        match norm {
            Ty::Map(k, _) => self.ty_contains_f64(env, &k),
            _ => true,
        }
    }

    fn is_map_indexed_write(&self, env: &Env, expr: ExprId) -> Option<(ExprId, ExprId)> {
        let ast = self.ast(env.file);
        let Expr::Index {
            base,
            index,
            safe: false,
        } = &ast.expr(expr).value
        else {
            return None;
        };
        let base_span = ast.expr(*base).span;
        let base_ty = self.types.get(&base_span).cloned().or_else(|| {
            self.resolve_local(env, *base)
                .and_then(|id| self.bindings.get(&id).cloned())
        })?;
        let mut norm = self.normalize(&base_ty);
        if let Ty::Draft(inner) = norm {
            norm = self.normalize(&inner);
        }
        matches!(norm, Ty::Map(..)).then_some((*base, *index))
    }

    fn is_map_safe_index(&self, env: &Env, expr: ExprId) -> Option<(ExprId, ExprId)> {
        let ast = self.ast(env.file);
        let Expr::Index {
            base,
            index,
            safe: true,
        } = &ast.expr(expr).value
        else {
            return None;
        };
        let base_span = ast.expr(*base).span;
        let base_ty = self.types.get(&base_span).cloned().or_else(|| {
            self.resolve_local(env, *base)
                .and_then(|id| self.bindings.get(&id).cloned())
        })?;
        let mut norm = self.normalize(&base_ty);
        if let Ty::Draft(inner) = norm {
            norm = self.normalize(&inner);
        }
        matches!(norm, Ty::Map(..)).then_some((*base, *index))
    }

    pub(super) fn is_set_stdlib_callee(&self, id: DefinitionId, name: &str) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Set")
            && def.name.value == name
    }

    pub(super) fn is_array_stdlib_callee(&self, id: DefinitionId, name: &str) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Array")
            && def.name.value == name
    }

    pub(super) fn is_map_stdlib_callee(&self, id: DefinitionId, name: &str) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Map")
            && def.name.value == name
    }

    pub(super) fn is_map_clear_callee(&self, id: DefinitionId) -> bool {
        self.is_map_stdlib_callee(id, "clear")
    }

    fn lower_expr_to_lin(&self, env: &Env, dbm: &Dbm, expr: ExprId) -> Option<LinExpr<Atom>> {
        if !self.is_int_expr(env, expr) {
            return None;
        }
        if let Some(c) = self.const_int_in_dbm(env, dbm, expr) {
            return Some(LinExpr::Const(c));
        }
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    )
                    && let [arg] = args.as_slice()
                {
                    if let Some(p) = self.resolve_place(env, arg.value) {
                        return Some(LinExpr::Pos {
                            atom: Atom::Len(p),
                            offset: 0,
                        });
                    }
                    if let Some(n) = self.literal_collection_len(env, arg.value) {
                        return Some(LinExpr::Const(n as i128));
                    }
                }
                if let Some(p) = self.resolve_place(env, expr) {
                    return Some(LinExpr::Pos {
                        atom: Atom::Val(p),
                        offset: 0,
                    });
                }
                None
            }
            Expr::Path(_) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(env.file, expr)
                    && let Some(place) = self.resolve_place(env, inner_arg)
                {
                    return Some(LinExpr::Pos {
                        atom: Atom::EntryLen(place),
                        offset: 0,
                    });
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.file, expr) {
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                    {
                        if let Some(p) = self.resolve_place(env, *arg) {
                            return Some(LinExpr::Pos {
                                atom: Atom::Len(p),
                                offset: 0,
                            });
                        }
                        if let Some(n) = self.literal_collection_len(env, *arg) {
                            return Some(LinExpr::Const(n as i128));
                        }
                    }
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(p) = self.resolve_place(env, *arg)
                    {
                        return Some(LinExpr::Pos {
                            atom: Atom::EntryVal(p),
                            offset: 0,
                        });
                    }
                }
                let p = self.resolve_place(env, expr)?;
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Member { safe: false, .. } => {
                let p = self.resolve_place(env, expr)?;
                Some(LinExpr::Pos {
                    atom: Atom::Val(p),
                    offset: 0,
                })
            }
            Expr::Unary { op, value } if op.value == "-" => {
                self.lower_expr_to_lin(env, dbm, *value)?.neg()
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_expr_to_lin(env, dbm, *left)?;
                let r = self.lower_expr_to_lin(env, dbm, *right)?;
                if op.value == "+" {
                    if let (
                        LinExpr::Pos {
                            atom: a,
                            offset: oa,
                        },
                        LinExpr::Pos {
                            atom: b,
                            offset: ob,
                        },
                    ) = (&l, &r)
                        && let Some((hi, bonus)) = dbm.find_diff_eq_sum(a, b)
                        && let Some(offset) = oa.checked_add(*ob).and_then(|s| s.checked_add(bonus))
                    {
                        return Some(LinExpr::Pos { atom: hi, offset });
                    }
                    l.add(r)
                } else {
                    l.sub(r)
                }
            }
            Expr::Binary { op, left, right } if op.value == "*" => {
                let l = self.lower_expr_to_lin(env, dbm, *left)?;
                let r = self.lower_expr_to_lin(env, dbm, *right)?;
                match (l, r) {
                    (LinExpr::Const(c), other) | (other, LinExpr::Const(c)) => other.scale(c),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn relate_range_in_dbm(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        val_expr: ExprId,
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
        truth: bool,
    ) {
        let ast = self.ast(env.file);
        let is_f64 = |e: ExprId| -> bool {
            let span = ast.expr(e).span;
            self.types
                .get(&span)
                .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::F64))
                || matches!(
                    &ast.expr(e).value,
                    Expr::Literal(lit) if matches!(super::literal(lit), Ok(Value::F64(_)))
                )
        };
        if is_f64(val_expr) || start.is_some_and(&is_f64) || end.is_some_and(&is_f64) {
            if !truth {
                return;
            }
            if let Some(vp) = self.resolve_place(env, val_expr) {
                dbm.add_float_bound(Atom::Val(vp), FloatConstraint::NonNaN, None, false);
            }
            if let Some(lo) = start {
                self.relate_f64_comparison(env, dbm, ">=", true, val_expr, lo);
            }
            if let Some(hi) = end {
                let op = if inclusive { "<=" } else { "<" };
                self.relate_f64_comparison(env, dbm, op, true, val_expr, hi);
            }
            return;
        }
        let Some(x_lin) = self.lower_expr_to_lin(env, dbm, val_expr).or_else(|| {
            self.resolve_place(env, val_expr).map(|p| LinExpr::Pos {
                atom: Atom::Val(p),
                offset: 0,
            })
        }) else {
            return;
        };
        if truth {
            if let Some(lo) = start {
                if let Some(lo_lin) = self.lower_expr_to_lin(env, dbm, lo)
                    && let Some(pred) = LinExpr::compare(">=", x_lin.clone(), lo_lin)
                {
                    dbm.assume(&pred);
                }
                self.relate_non_diff_comparison(env, dbm, ">=", val_expr, lo);
            }
            if let Some(hi) = end {
                let op = if inclusive { "<=" } else { "<" };
                if let Some(hi_lin) = self.lower_expr_to_lin(env, dbm, hi)
                    && let Some(pred) = LinExpr::compare(op, x_lin, hi_lin)
                {
                    dbm.assume(&pred);
                }
                self.relate_non_diff_comparison(env, dbm, op, val_expr, hi);
            }
        } else {
            let lo_pair = start.and_then(|lo| {
                let lo_lin = self.lower_expr_to_lin(env, dbm, lo)?;
                let pos = LinExpr::compare(">=", x_lin.clone(), lo_lin.clone())?;
                let neg = LinExpr::compare("<", x_lin.clone(), lo_lin)?;
                Some((pos, neg))
            });
            let hi_pair = end.and_then(|hi| {
                let hi_lin = self.lower_expr_to_lin(env, dbm, hi)?;
                let pos = LinExpr::compare(
                    if inclusive { "<=" } else { "<" },
                    x_lin.clone(),
                    hi_lin.clone(),
                )?;
                let neg = LinExpr::compare(if inclusive { ">" } else { ">=" }, x_lin, hi_lin)?;
                Some((pos, neg))
            });
            match (lo_pair, hi_pair) {
                (Some((lo_pos, lo_neg)), Some((hi_pos, hi_neg))) => {
                    let lo_holds = dbm.entails(&lo_pos);
                    let hi_holds = dbm.entails(&hi_pos);
                    match (lo_holds, hi_holds) {
                        (true, true) => dbm.unsat = true,
                        (true, false) => dbm.assume(&hi_neg),
                        (false, true) => dbm.assume(&lo_neg),
                        (false, false) => {
                            dbm.assume(&crate::ty::dbm::ProofPred::or(vec![lo_neg, hi_neg]));
                        }
                    }
                }
                (Some((_, lo_neg)), None) => dbm.assume(&lo_neg),
                (None, Some((_, hi_neg))) => dbm.assume(&hi_neg),
                (None, None) => {}
            }
        }
    }

    pub(super) fn relate_proofs(&self, env: &mut Env, test: ExprId, truth: bool) {
        let mut dbm = std::mem::take(&mut env.refinements.dbm);
        self.relate_proofs_in_dbm(env, &mut dbm, test, truth);
        env.refinements.dbm = dbm;
    }

    fn relate_proofs_in_dbm(&self, env: &Env, dbm: &mut Dbm, test: ExprId, truth: bool) {
        let ast = self.ast(env.file);
        match &ast.expr(test).value {
            Expr::In { value, target, .. } => match target {
                lang_syntax::syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    let mut mv = HashSet::new();
                    let mut rc = HashSet::new();
                    let mut ho = false;
                    for &b in start.iter().chain(end) {
                        self.collect_loop_mutations(env, b, &mut mv, &mut rc, &mut ho);
                    }
                    if mv.is_empty() && rc.is_empty() && !ho {
                        self.relate_range_in_dbm(env, dbm, *value, *start, *end, *inclusive, truth);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(target_expr) => {
                    if let Some(c_place) = self.resolve_place(env, *target_expr)
                        && let Some(k_atom) = self.key_expr_to_atom(env, dbm, *value)
                    {
                        if truth {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        } else {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                    }
                }
            },
            Expr::Literal(lit) => {
                if let Ok(Value::Bool(b)) = super::literal(lit)
                    && b != truth
                {
                    dbm.unsat = true;
                }
            }
            Expr::Path(_) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.file, test)
                    && intr == Intrinsic::KeyIn
                    && let [k_arg, c_arg] = val_args.as_slice()
                    && let Some(c_place) = self.resolve_place(env, *c_arg)
                    && let Some(k_atom) = self.key_expr_to_atom(env, dbm, *k_arg)
                {
                    if truth {
                        dbm.add_contains(Atom::Val(c_place), k_atom);
                    } else {
                        dbm.add_not_contains(Atom::Val(c_place), k_atom);
                    }
                    return;
                }
                let span = ast.expr(test).span;
                let is_bool = self
                    .types
                    .get(&span)
                    .is_some_and(|t| matches!(self.normalize(t), Ty::Bool));
                if is_bool && let Some(p) = self.resolve_place(env, test) {
                    dbm.add_bool(p, truth);
                }
            }
            Expr::Member { safe: false, .. } => {
                let span = ast.expr(test).span;
                let is_bool = self
                    .types
                    .get(&span)
                    .is_some_and(|t| matches!(self.normalize(t), Ty::Bool));
                if is_bool && let Some(p) = self.resolve_place(env, test) {
                    dbm.add_bool(p, truth);
                }
            }
            Expr::Unary { op, value } if op.value == "!" => {
                self.relate_proofs_in_dbm(env, dbm, *value, !truth);
            }
            Expr::Binary { op, left, right }
                if (op.value == "&&" && truth) || (op.value == "||" && !truth) =>
            {
                self.relate_proofs_in_dbm(env, dbm, *left, truth);
                // Soundness: if `right` mutates any variable/collection, drop invalidated `left` facts before `right`.
                let mut mutated_vars = HashSet::new();
                let mut resized_colls = HashSet::new();
                let mut has_open = false;
                self.collect_loop_mutations(
                    env,
                    *right,
                    &mut mutated_vars,
                    &mut resized_colls,
                    &mut has_open,
                );
                for var in mutated_vars {
                    dbm.forget_matching(|a| matches!(a, Atom::Val(p) if p.root == var));
                }
                for coll in resized_colls {
                    dbm.forget_matching(
                        |a| matches!(a, Atom::Len(p) | Atom::Val(p) if p.root == coll),
                    );
                }
                if has_open {
                    dbm.forget_matching(|a| match a {
                        Atom::Val(p) | Atom::Len(p) => {
                            self.live.contains(&p.root)
                                && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
                        }
                        _ => false,
                    });
                }
                self.relate_proofs_in_dbm(env, dbm, *right, truth);
            }
            Expr::Binary { op, left, right }
                if (op.value == "||" && truth) || (op.value == "&&" && !truth) =>
            {
                let mut left_dbm = dbm.clone();
                let mut right_dbm = dbm.clone();
                self.relate_proofs_in_dbm(env, &mut left_dbm, *left, truth);
                self.relate_proofs_in_dbm(env, &mut right_dbm, *right, truth);
                *dbm = Dbm::join(&left_dbm, &right_dbm);
                if let (Some(lp), Some(rp)) = (
                    self.expr_to_disj_pred(env, dbm, *left, truth),
                    self.expr_to_disj_pred(env, dbm, *right, truth),
                ) {
                    dbm.assume(&super::dbm::ProofPred::or(vec![lp, rp]));
                }
            }
            Expr::Call { callee, args } => {
                // Proof-carrying boolean return (`Iff<P>` / `Implies<P>` / custom bool proofs).
                if let Some(proofs) = env.refinements.call_proofs.get(&test) {
                    for cp in proofs {
                        if cp.is_payload {
                            continue;
                        }
                        let specialized = cp.pred.subst_subject_bool(truth);
                        if let Some(pred) = specialized.map_atoms(&mut |ra| match ra {
                            ReturnAtom::Caller(a) => Some(a.clone()),
                            _ => None,
                        }) {
                            dbm.assume(&pred);
                        }
                    }
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::KeyIn)
                    && let [k_arg, c_arg] = args.as_slice()
                    && let Some(c_place) = self.resolve_place(env, c_arg.value)
                    && let Some(k_atom) = self.key_expr_to_atom(env, dbm, k_arg.value)
                {
                    if truth {
                        dbm.add_contains(Atom::Val(c_place), k_atom);
                    } else {
                        dbm.add_not_contains(Atom::Val(c_place), k_atom);
                    }
                }
            }
            Expr::Binary { op, left, right }
                if matches!(op.value.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") =>
            {
                // Handle `m?[k] != None` / `m?[k] == None` membership tests.
                if matches!(op.value.as_str(), "==" | "!=") {
                    let compared = if self.is_none(env, *left) {
                        Some(*right)
                    } else if self.is_none(env, *right) {
                        Some(*left)
                    } else {
                        None
                    };
                    if let Some(cmp_expr) = compared
                        && let Some((base, index)) = self.is_map_safe_index(env, cmp_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                        && let Some(k_atom) = self.key_expr_to_atom(env, dbm, index)
                    {
                        let non_none =
                            matches!((op.value.as_str(), truth), ("==", false) | ("!=", true));
                        if non_none {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        } else {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                        return;
                    }
                    // Handle `cond == true` / `cond == false` / `cond != true` / `cond != false`.
                    let bool_lit = |e: ExprId| -> Option<bool> {
                        if let Expr::Literal(lit) = &ast.expr(e).value
                            && let Ok(Value::Bool(b)) = super::literal(lit)
                        {
                            Some(b)
                        } else {
                            None
                        }
                    };
                    if let Some(b) = bool_lit(*right) {
                        let eff = (op.value == "==") == truth;
                        self.relate_proofs_in_dbm(env, dbm, *left, if eff { b } else { !b });
                        return;
                    }
                    if let Some(b) = bool_lit(*left) {
                        let eff = (op.value == "==") == truth;
                        self.relate_proofs_in_dbm(env, dbm, *right, if eff { b } else { !b });
                        return;
                    }
                }
                if !self.is_int_expr(env, *left) || !self.is_int_expr(env, *right) {
                    // Isolated IEEE-754 `f64` narrowing (`x > 0.0`, `x >= 0.0`, `x <= 1.0`, `x != 0.0`, `x == x`).
                    self.relate_f64_comparison(env, dbm, op.value.as_str(), truth, *left, *right);
                    return;
                }
                let effective = match (op.value.as_str(), truth) {
                    (s, true) => s,
                    ("==", false) => "!=",
                    ("!=", false) => "==",
                    ("<", false) => ">=",
                    ("<=", false) => ">",
                    (">", false) => "<=",
                    (">=", false) => "<",
                    _ => return,
                };
                if let (Some(l), Some(r)) = (
                    self.lower_expr_to_lin(env, dbm, *left),
                    self.lower_expr_to_lin(env, dbm, *right),
                ) && let Some(pred) = LinExpr::compare(effective, l, r)
                {
                    dbm.assume(&pred);
                }
                // Targeted 2D stride / rectangle product bound `a * b <= rhs` / `rhs >= a * b`.
                if matches!(effective, "<=" | ">=") {
                    let (mul_side, rhs_side) = if effective == "<=" {
                        (*left, *right)
                    } else {
                        (*right, *left)
                    };
                    if let Expr::Binary {
                        op: mop,
                        left: ma,
                        right: mb,
                    } = &ast.expr(mul_side).value
                        && mop.value == "*"
                    {
                        let a_at = self.expr_to_atom(env, dbm, *ma);
                        let b_at = self.expr_to_atom(env, dbm, *mb);
                        let rhs_at = self.expr_to_atom(env, dbm, rhs_side);
                        dbm.add_mul_le(a_at, b_at, rhs_at);
                    }
                }
                // Always also check non-difference `a + b <= c` comparisons so `sum_le` is recorded
                // even when one operand happens to equal `0` on the first loop iteration!
                self.relate_non_diff_comparison(env, dbm, effective, *left, *right);
            }
            _ => {}
        }
    }

    fn relate_f64_comparison(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        op: &str,
        truth: bool,
        left: ExprId,
        right: ExprId,
    ) {
        let ast = self.ast(env.file);
        let is_f64 = |e: ExprId| -> bool {
            let span = ast.expr(e).span;
            self.types
                .get(&span)
                .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::F64))
                || matches!(
                    &ast.expr(e).value,
                    Expr::Literal(lit) if matches!(super::literal(lit), Ok(Value::F64(_)))
                )
        };
        if !is_f64(left) && !is_f64(right) {
            return;
        }
        // `(x - x) == 0.0` (or `0.0 == (x - x)`) proves `Finite(x)` (IEEE-754 identity).
        if matches!(op, "==" | "!=") {
            let is_zero = |e: ExprId, dbm: &mut Dbm| -> bool {
                matches!(
                    self.key_expr_to_atom(env, dbm, e),
                    Some(Atom::KeyConst(KeyConst::F64(bits))) if f64::from_bits(bits) == 0.0
                )
            };
            let self_sub_place = |e: ExprId| -> Option<Place> {
                if let Expr::Binary {
                    op: sub_op,
                    left: sl,
                    right: sr,
                } = &ast.expr(e).value
                    && sub_op.value == "-"
                    && let (Some(lp), Some(rp)) =
                        (self.resolve_place(env, *sl), self.resolve_place(env, *sr))
                    && lp == rp
                {
                    return Some(lp);
                }
                None
            };
            let finite_place = if is_zero(right, dbm) {
                self_sub_place(left)
            } else if is_zero(left, dbm) {
                self_sub_place(right)
            } else {
                None
            };
            if let Some(fp) = finite_place {
                let holds = if op == "==" { truth } else { !truth };
                dbm.add_float_bound(Atom::Val(fp), FloatConstraint::Finite, None, !holds);
                return;
            }
        }
        // `x == x` / `x != x` proves `NonNaN(x)` (or its negation).
        if matches!(op, "==" | "!=")
            && let (Some(lp), Some(rp)) = (
                self.resolve_place(env, left),
                self.resolve_place(env, right),
            )
            && lp == rp
        {
            let holds = if op == "==" { truth } else { !truth };
            dbm.add_float_bound(Atom::Val(lp), FloatConstraint::NonNaN, None, !holds);
            return;
        }
        // Only narrow when `truth == true` (false branch of IEEE-754 `<`/`<=`/`>`/`>=` could be NaN!).
        if !truth {
            if op == "==" {
                // `!(x == 0.0)` when `x` is already known `NonNaN` proves `NonZero`.
                if let Some(lp) = self.resolve_place(env, left)
                    && let Some(Atom::KeyConst(KeyConst::F64(bits))) =
                        self.key_expr_to_atom(env, dbm, right)
                    && f64::from_bits(bits) == 0.0
                    && dbm.entails_float_bound(
                        &Atom::Val(lp.clone()),
                        FloatConstraint::NonNaN,
                        None,
                        false,
                    )
                {
                    dbm.add_float_bound(Atom::Val(lp), FloatConstraint::NonZero, None, false);
                }
            }
            return;
        }
        let apply_place_const = |dbm: &mut Dbm, place: Place, cmp: &str, bits: u64| {
            let v = f64::from_bits(bits);
            let at = Atom::Val(place);
            let rhs = Atom::KeyConst(KeyConst::F64(bits));
            match cmp {
                "!=" if v == 0.0 => {
                    if dbm.entails_float_bound(&at, FloatConstraint::NonNaN, None, false) {
                        dbm.add_float_bound(at, FloatConstraint::NonZero, None, false);
                    }
                }
                "==" if !v.is_nan() => {
                    if v.is_finite() {
                        dbm.add_float_bound(at.clone(), FloatConstraint::Finite, None, false);
                    } else {
                        dbm.add_float_bound(at.clone(), FloatConstraint::NonNaN, None, false);
                    }
                    dbm.add_float_bound(at.clone(), FloatConstraint::Ge, Some(&rhs), false);
                    dbm.add_float_bound(at, FloatConstraint::Le, Some(&rhs), false);
                }
                ">=" => dbm.add_float_bound(at, FloatConstraint::Ge, Some(&rhs), false),
                ">" => dbm.add_float_bound(at, FloatConstraint::Gt, Some(&rhs), false),
                "<=" => dbm.add_float_bound(at, FloatConstraint::Le, Some(&rhs), false),
                "<" => dbm.add_float_bound(at, FloatConstraint::Lt, Some(&rhs), false),
                _ => {}
            }
        };
        if let Some(lp) = self.resolve_place(env, left)
            && let Some(Atom::KeyConst(KeyConst::F64(bits))) =
                self.key_expr_to_atom(env, dbm, right)
        {
            apply_place_const(dbm, lp, op, bits);
        } else if let Some(rp) = self.resolve_place(env, right)
            && let Some(Atom::KeyConst(KeyConst::F64(bits))) = self.key_expr_to_atom(env, dbm, left)
        {
            let flipped = match op {
                "<" => ">",
                "<=" => ">=",
                ">" => "<",
                ">=" => "<=",
                other => other,
            };
            apply_place_const(dbm, rp, flipped, bits);
        } else if let (Some(lp), Some(rp)) = (
            self.resolve_place(env, left),
            self.resolve_place(env, right),
        ) {
            let la = Atom::Val(lp);
            let ra = Atom::Val(rp);
            match op {
                "<=" => dbm.add_float_bound(la, FloatConstraint::Le, Some(&ra), false),
                "<" => dbm.add_float_bound(la, FloatConstraint::Lt, Some(&ra), false),
                ">=" => dbm.add_float_bound(la, FloatConstraint::Ge, Some(&ra), false),
                ">" => dbm.add_float_bound(la, FloatConstraint::Gt, Some(&ra), false),
                "==" => {
                    dbm.add_float_bound(la.clone(), FloatConstraint::Le, Some(&ra), false);
                    dbm.add_float_bound(la, FloatConstraint::Ge, Some(&ra), false);
                }
                _ => {}
            }
        }
    }

    fn expr_to_disj_pred(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        expr: ExprId,
        truth: bool,
    ) -> Option<super::dbm::ProofPred<Atom>> {
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Unary { op, value } if op.value == "!" => {
                self.expr_to_disj_pred(env, dbm, *value, !truth)
            }
            Expr::Binary { op, left, right }
                if (op.value == "||" && truth) || (op.value == "&&" && !truth) =>
            {
                let l = self.expr_to_disj_pred(env, dbm, *left, truth)?;
                let r = self.expr_to_disj_pred(env, dbm, *right, truth)?;
                Some(super::dbm::ProofPred::or(vec![l, r]))
            }
            Expr::Binary { op, left, right }
                if (op.value == "&&" && truth) || (op.value == "||" && !truth) =>
            {
                let l = self.expr_to_disj_pred(env, dbm, *left, truth)?;
                let r = self.expr_to_disj_pred(env, dbm, *right, truth)?;
                Some(super::dbm::ProofPred::and(vec![l, r]))
            }
            Expr::Binary { op, left, right }
                if matches!(op.value.as_str(), "==" | "!=" | "<" | "<=" | ">" | ">=") =>
            {
                let effective = if truth {
                    op.value.as_str()
                } else {
                    match op.value.as_str() {
                        "==" => "!=",
                        "!=" => "==",
                        "<" => ">=",
                        "<=" => ">",
                        ">" => "<=",
                        ">=" => "<",
                        _ => return None,
                    }
                };
                let l = self.lower_expr_to_lin(env, dbm, *left)?;
                let r = self.lower_expr_to_lin(env, dbm, *right)?;
                LinExpr::compare(effective, l, r)
            }
            Expr::Path(_) | Expr::Member { .. } => {
                let span = ast.expr(expr).span;
                let is_bool = self
                    .types
                    .get(&span)
                    .is_some_and(|t| matches!(self.normalize(t).erased_base(), Ty::Bool));
                if is_bool && let Some(p) = self.resolve_place(env, expr) {
                    Some(super::dbm::ProofPred::Bool {
                        atom: Atom::Val(p),
                        negated: !truth,
                    })
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn relate_non_diff_comparison(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        op: &str,
        left: ExprId,
        right: ExprId,
    ) {
        let ast = self.ast(env.file);
        // Handle `a + b <= rhs` / `a + b < rhs` when `b` has a known lower bound (e.g., `i + m <= n` in String::split!).
        if let Expr::Binary {
            op: bop,
            left: a,
            right: b,
        } = &ast.expr(left).value
            && bop.value == "+"
            && matches!(op, "<=" | "<" | "==")
            && let Some(rhs_lin) = self.lower_expr_to_lin(env, dbm, right)
        {
            let a_at = self
                .resolve_place(env, *a)
                .map(Atom::Val)
                .unwrap_or_else(|| self.expr_to_atom(env, dbm, *a));
            let b_at = self
                .resolve_place(env, *b)
                .map(Atom::Val)
                .unwrap_or_else(|| self.expr_to_atom(env, dbm, *b));
            let c_at = self
                .resolve_place(env, right)
                .map(Atom::Val)
                .unwrap_or_else(|| self.expr_to_atom(env, dbm, right));
            if !matches!(a_at, Atom::Temp(_) | Atom::Zero)
                && !matches!(b_at, Atom::Temp(_) | Atom::Zero)
                && !matches!(c_at, Atom::Temp(_) | Atom::Zero)
            {
                dbm.add_sum_le(a_at, b_at, c_at, if op == "<" { -1 } else { 0 });
            }
            for &(x, y) in &[(*a, *b), (*b, *a)] {
                if let Some(x_lin) = self.lower_expr_to_lin(env, dbm, x) {
                    let y_t = dbm.fresh_temp();
                    self.constrain_expr(env, dbm, &y_t, y);
                    let y_lb = dbm.lb(&y_t);
                    dbm.project_out(|at| *at == y_t);
                    if let Some(lb) = y_lb
                        && let Some(shifted) = x_lin.add(LinExpr::Const(lb))
                    {
                        let cmp_op = if op == "==" { "<=" } else { op };
                        if let Some(pred) = LinExpr::compare(cmp_op, shifted, rhs_lin.clone()) {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
        }
        // Symmetric: `lhs >= a + b` / `lhs > a + b`.
        if matches!(op, ">=" | ">" | "==") {
            let flipped = match op {
                ">=" => "<=",
                ">" => "<",
                _ => "==",
            };
            if let Expr::Binary { op: bop, .. } = &ast.expr(right).value
                && bop.value == "+"
            {
                self.relate_non_diff_comparison(env, dbm, flipped, right, left);
            }
        }
    }

    // -------------------------------------------------------------------------
    // O(1) Expression Transfer Lemmas into DBM
    // -------------------------------------------------------------------------

    pub(super) fn constrain_expr(&self, env: &Env, dbm: &mut Dbm, target: &Atom, expr: ExprId) {
        if dbm.unsat {
            return;
        }
        // 1. Exact constant.
        if let Some(c) = self.const_int_in_dbm(env, dbm, expr) {
            dbm.add_eq(target.clone(), Atom::Zero, c);
            return;
        }
        // 2. Direct Place.
        if let Some(place) = self.resolve_place(env, expr) {
            dbm.add_eq(target.clone(), Atom::Val(place), 0);
            if let Expr::Index {
                base, safe: false, ..
            } = &self.ast(env.file).expr(expr).value
            {
                let base_ty = self
                    .types
                    .get(&self.ast(env.file).expr(*base).span)
                    .cloned()
                    .or_else(|| {
                        self.resolve_local(env, *base)
                            .and_then(|id| self.bindings.get(&id).cloned())
                    });
                if base_ty.is_some_and(|t| self.normalize(&t) == Ty::Bytes) {
                    dbm.add_le(Atom::Zero, target.clone(), 0);
                    dbm.add_le(target.clone(), Atom::Zero, 255);
                }
            }
            if let Some(expr_ty) = self.types.get(&self.ast(env.file).expr(expr).span).cloned() {
                self.constrain_atom_from_ty(env, dbm, target, &expr_ty);
            }
            return;
        }
        // Seed first-class refinement bounds from the expression's static type (e.g., `idxs[i]` where `idxs: [](0..Len<verts>)`).
        if let Some(expr_ty) = self.types.get(&self.ast(env.file).expr(expr).span).cloned()
            && matches!(self.normalize(&expr_ty), Ty::Refined(..) | Ty::Literal(_))
        {
            self.constrain_atom_from_ty(env, dbm, target, &expr_ty);
        }
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Path(_) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(env.file, expr)
                    && let Some(place) = self.resolve_place(env, inner_arg)
                {
                    dbm.add_eq(target.clone(), Atom::EntryLen(place), 0);
                    return;
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.file, expr) {
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(place) = self.resolve_place(env, *arg)
                    {
                        dbm.add_eq(target.clone(), Atom::EntryVal(place), 0);
                        return;
                    }
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                    {
                        self.constrain_len_expr(env, dbm, target, *arg);
                    }
                }
            }
            Expr::Call { callee, args } => {
                // `pre(x)`
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(place) = self.resolve_place(env, arg.value)
                {
                    dbm.add_eq(target.clone(), Atom::EntryVal(place), 0);
                    return;
                }
                // `len(x)`
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && matches!(
                        self.hir.intrinsic(id),
                        Some(Intrinsic::Len | Intrinsic::ProofLen)
                    )
                    && let [arg] = args.as_slice()
                {
                    self.constrain_len_expr(env, dbm, target, arg.value);
                    return;
                }
                // Inline call return proofs (e.g., `xs[lower_bound(xs, t)]`, `10 / abs_pos()`).
                if let Some(proofs) = env.refinements.call_proofs.get(&expr) {
                    for cp in proofs {
                        if cp.is_payload {
                            continue;
                        }
                        if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                            ReturnAtom::SubjectVal(p) if p.is_empty() => Some(target.clone()),
                            ReturnAtom::Caller(a) => Some(a.clone()),
                            _ => None,
                        }) {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
            Expr::Unary { op, value } if op.value == "-" => {
                let a = self.expr_to_atom(env, dbm, *value);
                if let Some(lo) = dbm.lb(&a)
                    && let Some(neg_lo) = lo.checked_neg()
                {
                    dbm.add_le(target.clone(), Atom::Zero, neg_lo);
                }
                if let Some(hi) = dbm.ub(&a)
                    && let Some(neg_hi) = hi.checked_neg()
                {
                    dbm.add_le(Atom::Zero, target.clone(), hi);
                    let _ = neg_hi;
                }
                if dbm.is_nonzero(&a) {
                    dbm.add_ne(target.clone(), Atom::Zero, 0);
                }
            }
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "+" => {
                    // Check Convex Midpoint Lemma A: `lo + (hi - lo) / k` or `(hi - lo) / k + lo` (k >= 2).
                    if self.try_convex_midpoint_add(env, dbm, target, *left, *right)
                        || self.try_convex_midpoint_add(env, dbm, target, *right, *left)
                    {
                        return;
                    }
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if let Some(cb) = dbm.exact(&b) {
                        dbm.add_eq(target.clone(), a.clone(), cb);
                    } else if let Some(ca) = dbm.exact(&a) {
                        dbm.add_eq(target.clone(), b.clone(), ca);
                    } else {
                        if let Some(lb_b) = dbm.lb(&b)
                            && let Some(neg) = lb_b.checked_neg()
                        {
                            // target >= a + lb(b)  <=>  a - target <= -lb(b)
                            dbm.add_le(a.clone(), target.clone(), neg);
                        }
                        if let Some(ub_b) = dbm.ub(&b) {
                            // target <= a + ub(b)  <=>  target - a <= ub(b)
                            dbm.add_le(target.clone(), a.clone(), ub_b);
                        }
                        if let Some(lb_a) = dbm.lb(&a)
                            && let Some(neg) = lb_a.checked_neg()
                        {
                            dbm.add_le(b.clone(), target.clone(), neg);
                        }
                        if let Some(ub_a) = dbm.ub(&a) {
                            dbm.add_le(target.clone(), b.clone(), ub_a);
                        }
                        if let (Some(la), Some(lb)) = (dbm.lb(&a), dbm.lb(&b))
                            && let Some(sum) = la.checked_add(lb)
                            && let Some(neg) = sum.checked_neg()
                        {
                            dbm.add_le(Atom::Zero, target.clone(), neg);
                        }
                        if let (Some(ua), Some(ub)) = (dbm.ub(&a), dbm.ub(&b))
                            && let Some(sum) = ua.checked_add(ub)
                        {
                            dbm.add_le(target.clone(), Atom::Zero, sum);
                        }
                        for (rhs_atom, k) in dbm.sum_upper_bounds(&a, &b) {
                            dbm.add_le(target.clone(), rhs_atom, k);
                        }
                        if let Some((hi_atom, bonus)) = dbm.find_diff_eq_sum(&a, &b) {
                            dbm.add_eq(target.clone(), hi_atom, bonus);
                        }
                        // Record exact Layer 2 linear relation `target == a + b`.
                        dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), -1), (b.clone(), -1)], 0);
                        dbm.add_lin_le(&[(target.clone(), -1), (a.clone(), 1), (b.clone(), 1)], 0);
                        // Targeted 2D stride lemma: `y * stride + x < cap` when `0 <= y < h`, `0 <= x < stride`, `h * stride <= cap`.
                        let try_stride = |dbm: &mut Dbm, prod: &Atom, off: &Atom| {
                            if let Some((f1, f2)) = dbm.find_prod_eq(prod)
                                && dbm.is_nonneg(off)
                            {
                                // Case 1: `f1` is `y`, `f2` is `stride`.
                                if dbm.is_nonneg(&f1) && dbm.entails_le(off, &f2, -1) {
                                    for cap in dbm.find_mul_le_for_stride(&f1, &f2) {
                                        dbm.add_le(target.clone(), cap, -1);
                                    }
                                }
                                // Case 2: `f2` is `y`, `f1` is `stride`.
                                if dbm.is_nonneg(&f2) && dbm.entails_le(off, &f1, -1) {
                                    for cap in dbm.find_mul_le_for_stride(&f2, &f1) {
                                        dbm.add_le(target.clone(), cap, -1);
                                    }
                                }
                            }
                        };
                        try_stride(dbm, &a, &b);
                        try_stride(dbm, &b, &a);
                    }
                }
                "-" => {
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if let Some(cb) = dbm.exact(&b)
                        && let Some(neg_cb) = cb.checked_neg()
                    {
                        dbm.add_eq(target.clone(), a.clone(), neg_cb);
                    } else {
                        // Direct difference bounds from closed matrix: `a - b <= diff_ub(a, b)` & `b - a <= diff_ub(b, a)`!
                        if let Some(du) = dbm.diff_ub(&a, &b) {
                            dbm.add_le(target.clone(), Atom::Zero, du);
                        }
                        if let Some(dl) = dbm.diff_ub(&b, &a) {
                            // b - a <= dl => -(a - b) <= dl => 0 - target <= dl
                            dbm.add_le(Atom::Zero, target.clone(), dl);
                        }
                        if let Some(lb_b) = dbm.lb(&b)
                            && let Some(neg) = lb_b.checked_neg()
                        {
                            // target <= a - lb(b)  <=>  target - a <= -lb(b)
                            dbm.add_le(target.clone(), a.clone(), neg);
                        }
                        if let Some(ub_b) = dbm.ub(&b) {
                            // target >= a - ub(b)  <=>  a - target <= ub(b)
                            dbm.add_le(a.clone(), target.clone(), ub_b);
                        }
                        dbm.add_diff_eq(target.clone(), a, b, 0);
                    }
                }
                "*" => {
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if let Some(ca) = dbm.exact(&a) {
                        if ca == 0 {
                            dbm.add_eq(target.clone(), Atom::Zero, 0);
                        } else if ca == 1 {
                            dbm.add_eq(target.clone(), b.clone(), 0);
                        } else if let Some(neg_ca) = ca.checked_neg() {
                            dbm.add_lin_le(&[(target.clone(), 1), (b.clone(), neg_ca)], 0);
                            dbm.add_lin_le(&[(target.clone(), -1), (b.clone(), ca)], 0);
                        }
                    } else if let Some(cb) = dbm.exact(&b) {
                        if cb == 0 {
                            dbm.add_eq(target.clone(), Atom::Zero, 0);
                        } else if cb == 1 {
                            dbm.add_eq(target.clone(), a.clone(), 0);
                        } else if let Some(neg_cb) = cb.checked_neg() {
                            dbm.add_lin_le(&[(target.clone(), 1), (a.clone(), neg_cb)], 0);
                            dbm.add_lin_le(&[(target.clone(), -1), (a.clone(), cb)], 0);
                        }
                    }
                    if dbm.is_pos(&a) && dbm.is_pos(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), -1);
                        dbm.add_le(a.clone(), target.clone(), 0);
                        dbm.add_le(b.clone(), target.clone(), 0);
                    } else if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                    }
                    dbm.add_prod_eq(target.clone(), a.clone(), b.clone());
                    if dbm.is_nonneg(&a) && dbm.is_pos(&b) {
                        for cap in dbm.find_mul_le_for_stride(&a, &b) {
                            dbm.add_le(target.clone(), cap, -1);
                        }
                    }
                    if dbm.is_nonneg(&b) && dbm.is_pos(&a) {
                        for cap in dbm.find_mul_le_for_stride(&b, &a) {
                            dbm.add_le(target.clone(), cap, -1);
                        }
                    }
                    if dbm.is_nonzero(&a) && dbm.is_nonzero(&b) {
                        dbm.add_ne(target.clone(), Atom::Zero, 0);
                    }
                    if let (Some(la), Some(ua), Some(lb), Some(ub)) =
                        (dbm.lb(&a), dbm.ub(&a), dbm.lb(&b), dbm.ub(&b))
                        && let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                            la.checked_mul(lb),
                            la.checked_mul(ub),
                            ua.checked_mul(lb),
                            ua.checked_mul(ub),
                        )
                    {
                        let min_p = p1.min(p2).min(p3).min(p4);
                        let max_p = p1.max(p2).max(p3).max(p4);
                        if let Some(neg) = min_p.checked_neg() {
                            dbm.add_le(Atom::Zero, target.clone(), neg);
                        }
                        dbm.add_le(target.clone(), Atom::Zero, max_p);
                    }
                }
                "/" => {
                    // Check Convex Midpoint Lemma B: `(lo + hi) / 2` when `0 <= lo <= hi`.
                    if self.try_convex_midpoint_div(env, dbm, target, *left, *right) {
                        return;
                    }
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_pos(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), a.clone(), 0);
                        if dbm.is_pos(&a) && dbm.lb(&b).is_some_and(|k| k >= 2) {
                            // a >= 1, b >= 2 => a / b <= a - 1
                            dbm.add_le(target.clone(), a.clone(), -1);
                        }
                        if dbm.entails_le(&b, &a, 0) {
                            // a >= b > 0 => a / b >= 1
                            dbm.add_le(Atom::Zero, target.clone(), -1);
                        }
                    }
                }
                "%" => {
                    // Non-negative Modulo Lemma: `a >= 0 && b > 0 => 0 <= a % b < b && a % b <= a`.
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_pos(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), b, -1);
                        dbm.add_le(target.clone(), a, 0);
                    }
                }
                "&" => {
                    // Two's-complement BigInt bitwise AND: if either operand is >= 0,
                    // its infinite sign-bit prefix is 0, so `0 <= (a & b) <= nonneg_operand`.
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), b.clone(), 0);
                    }
                    if dbm.is_nonneg(&a) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), a, 0);
                    }
                }
                "|" | "^" => {
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                    }
                }
                ">>" => {
                    // Arithmetic right shift on non-negative `a` with `b >= 0`: `0 <= (a >> b) <= a`.
                    let a = self
                        .resolve_place(env, *left)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *left));
                    let b = self
                        .resolve_place(env, *right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, *right));
                    if dbm.is_nonneg(&a) && dbm.is_nonneg(&b) {
                        dbm.add_le(Atom::Zero, target.clone(), 0);
                        dbm.add_le(target.clone(), a.clone(), 0);
                        if dbm.is_pos(&a) && dbm.is_pos(&b) {
                            dbm.add_le(target.clone(), a.clone(), -1);
                        }
                        if let (Some(ua), Some(lb)) = (dbm.ub(&a), dbm.lb(&b))
                            && ua >= 0
                            && lb >= 0
                        {
                            let shifted = if lb >= 127 { 0 } else { ua >> (lb as u32) };
                            dbm.add_le(target.clone(), Atom::Zero, shifted);
                        }
                    }
                }
                _ => {}
            },
            Expr::Index {
                base, safe: false, ..
            } => {
                if self
                    .types
                    .get(&ast.expr(*base).span)
                    .is_some_and(|t| self.normalize(t) == Ty::Bytes)
                {
                    dbm.add_le(Atom::Zero, target.clone(), 0);
                    dbm.add_le(target.clone(), Atom::Zero, 255);
                }
            }
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    self.constrain_expr(env, dbm, target, tail);
                }
            }
            _ => {}
        }
    }

    /// Convex Midpoint Lemma A: `lo + (hi - lo) / k` with constant `k >= 2`:
    /// `lo <= hi => lo <= target <= hi`, and `lo < hi => lo <= target <= hi - 1`.
    fn try_convex_midpoint_add(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        target: &Atom,
        lo_expr: ExprId,
        div_expr: ExprId,
    ) -> bool {
        let ast = self.ast(env.file);
        let Expr::Binary {
            op,
            left: diff_expr,
            right: denom_expr,
        } = &ast.expr(div_expr).value
        else {
            return false;
        };
        if op.value != "/" {
            return false;
        }
        let Some(k) = self.const_int_in_dbm(env, dbm, *denom_expr) else {
            return false;
        };
        if k < 2 {
            return false;
        }
        let Expr::Binary {
            op: sub_op,
            left: hi_expr,
            right: lo_expr2,
        } = &ast.expr(*diff_expr).value
        else {
            return false;
        };
        if sub_op.value != "-" {
            return false;
        }
        let lo = self.expr_to_atom(env, dbm, lo_expr);
        let lo2 = self.expr_to_atom(env, dbm, *lo_expr2);
        if !(lo == lo2 || (dbm.entails_le(&lo, &lo2, 0) && dbm.entails_le(&lo2, &lo, 0))) {
            return false;
        }
        let hi = self.expr_to_atom(env, dbm, *hi_expr);
        if !dbm.entails_le(&lo, &hi, 0) {
            return false;
        }
        // lo <= target
        dbm.add_le(lo.clone(), target.clone(), 0);
        if dbm.entails_le(&lo, &hi, -1) {
            // lo < hi => target <= hi - 1
            dbm.add_le(target.clone(), hi, -1);
        } else {
            // lo <= hi => target <= hi
            dbm.add_le(target.clone(), hi, 0);
        }
        true
    }

    /// Convex Midpoint Lemma B: `(lo + hi) / 2` when `0 <= lo <= hi` (or `0 <= hi <= lo`).
    fn try_convex_midpoint_div(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        target: &Atom,
        sum_expr: ExprId,
        denom_expr: ExprId,
    ) -> bool {
        if self.const_int_in_dbm(env, dbm, denom_expr) != Some(2) {
            return false;
        }
        let Expr::Binary { op, left, right } = &self.ast(env.file).expr(sum_expr).value else {
            return false;
        };
        if op.value != "+" {
            return false;
        }
        let a = self.expr_to_atom(env, dbm, *left);
        let b = self.expr_to_atom(env, dbm, *right);
        if !dbm.is_nonneg(&a) || !dbm.is_nonneg(&b) {
            return false;
        }
        let (lo, hi) = if dbm.entails_le(&a, &b, 0) {
            (a, b)
        } else if dbm.entails_le(&b, &a, 0) {
            (b, a)
        } else {
            return false;
        };
        dbm.add_le(lo.clone(), target.clone(), 0);
        if dbm.entails_le(&lo, &hi, -1) {
            dbm.add_le(target.clone(), hi, -1);
        } else {
            dbm.add_le(target.clone(), hi, 0);
        }
        true
    }

    pub(super) fn expr_to_atom(&self, env: &Env, dbm: &mut Dbm, expr: ExprId) -> Atom {
        if let Some(c) = self.const_int_in_dbm(env, dbm, expr) {
            if c == 0 {
                return Atom::Zero;
            }
            let t = dbm.fresh_temp();
            dbm.add_eq(t.clone(), Atom::Zero, c);
            return t;
        }
        if let Some(v) = self.eval_const_f64_bound(env.file, expr) {
            return Atom::KeyConst(KeyConst::F64(v.to_bits()));
        }
        if let Some(p) = self.resolve_place(env, expr) {
            let a = Atom::Val(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        if let Some(inner_arg) = self.erased_pre_in_len_call(env.file, expr)
            && let Some(p) = self.resolve_place(env, inner_arg)
        {
            let a = Atom::EntryLen(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        if let Some((_, Intrinsic::ProofLen, val_args)) = self.erased_type_fn_call(env.file, expr)
            && let [arg] = val_args.as_slice()
            && let Some(p) = self.resolve_place(env, *arg)
        {
            let a = Atom::Len(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        if let Expr::Call { callee, args } = &self.ast(env.file).expr(expr).value
            && let Expr::Path(path) = &self.ast(env.file).expr(*callee).value
            && let Some(id) = self.resolve(path.span)
            && matches!(
                self.hir.intrinsic(id),
                Some(Intrinsic::Len | Intrinsic::ProofLen)
            )
            && let [arg] = args.as_slice()
            && let Some(p) = self.resolve_place(env, arg.value)
        {
            let a = Atom::Len(p);
            dbm.ensure_atom(a.clone());
            return a;
        }
        let t = dbm.fresh_temp();
        self.constrain_expr(env, dbm, &t, expr);
        if let Some(ty) = self.types.get(&self.ast(env.file).expr(expr).span).cloned()
            && let Ty::Refined(_, refs) = self.normalize(&ty)
        {
            let subj = LinExpr::Pos {
                atom: t.clone(),
                offset: 0,
            };
            for r in &refs {
                match r {
                    super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                        if let Some(lo_b) = lo
                            && let Some(lo_lin) = self.bound_expr_to_lin(env, dbm, lo_b)
                            && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                        {
                            dbm.assume(&pred);
                        }
                        if let Some(hi_b) = hi
                            && let Some(hi_lin) = self.bound_expr_to_lin(env, dbm, hi_b)
                            && let Some(pred) = LinExpr::compare(
                                if *inclusive { "<=" } else { "<" },
                                subj.clone(),
                                hi_lin,
                            )
                        {
                            dbm.assume(&pred);
                        }
                    }
                    super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                        if let Some(lo_b) = lo
                            && let Some(rhs) = self.float_bound_to_atom(env, dbm, lo_b)
                        {
                            dbm.assume(&super::dbm::ProofPred::FloatBound {
                                atom: t.clone(),
                                constraint: super::dbm::FloatConstraint::Ge,
                                rhs: Some(rhs),
                                negated: false,
                            });
                        }
                        if let Some(hi_b) = hi
                            && let Some(rhs) = self.float_bound_to_atom(env, dbm, hi_b)
                        {
                            dbm.assume(&super::dbm::ProofPred::FloatBound {
                                atom: t.clone(),
                                constraint: if *inclusive {
                                    super::dbm::FloatConstraint::Le
                                } else {
                                    super::dbm::FloatConstraint::Lt
                                },
                                rhs: Some(rhs),
                                negated: false,
                            });
                        }
                    }
                    super::TypeRefinement::SingletonExpr(b) => {
                        if let Some(rhs) = self.bound_expr_to_lin(env, dbm, b)
                            && let Some(pred) = LinExpr::compare("==", subj.clone(), rhs)
                        {
                            dbm.assume(&pred);
                        }
                    }
                    _ => {}
                }
            }
        }
        t
    }

    pub(super) fn literal_collection_len(&self, env: &Env, expr: ExprId) -> Option<usize> {
        let ast = self.ast(env.file);
        let span = ast.expr(expr).span;
        if let Some(val) = self.static_values.get(&span) {
            match val {
                Value::Str(s) => return Some(s.chars().count()),
                Value::Bytes(b) => return Some(b.len()),
                Value::Array(items) => return Some(items.len()),
                Value::Map(entries) => return Some(entries.len()),
                _ => {}
            }
        }
        match &ast.expr(expr).value {
            Expr::Array(items) => Some(items.len()),
            Expr::Map(entries) if entries.is_empty() => Some(0),
            Expr::Literal(lit) => match super::literal(lit).ok()? {
                Value::Str(s) => Some(s.chars().count()),
                Value::Bytes(b) => Some(b.len()),
                _ => None,
            },
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                match self.static_constant_value(id)? {
                    Value::Str(s) => Some(s.chars().count()),
                    Value::Bytes(b) => Some(b.len()),
                    Value::Array(items) => Some(items.len()),
                    Value::Map(entries) => Some(entries.len()),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn constrain_atom_from_ty(&self, env: &Env, dbm: &mut Dbm, target: &Atom, ty: &Ty) {
        use num_traits::ToPrimitive;
        let norm = self.normalize(ty);
        match &norm {
            Ty::Literal(Value::Int(n)) => {
                if let Some(c) = n.to_i128() {
                    dbm.add_eq(target.clone(), Atom::Zero, c);
                }
            }
            Ty::Refined(base, refs) => {
                self.constrain_atom_from_ty(env, dbm, target, base);
                let subj = LinExpr::Pos {
                    atom: target.clone(),
                    offset: 0,
                };
                for r in refs {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) = self.bound_expr_to_lin(env, dbm, lo_b)
                                && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                            {
                                dbm.assume(&pred);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) = self.bound_expr_to_lin(env, dbm, hi_b)
                                && let Some(pred) = LinExpr::compare(
                                    if *inclusive { "<=" } else { "<" },
                                    subj.clone(),
                                    hi_lin,
                                )
                            {
                                dbm.assume(&pred);
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            if let Some(lo_b) = lo
                                && let Some(rhs) = self.float_bound_to_atom(env, dbm, lo_b)
                            {
                                dbm.assume(&super::dbm::ProofPred::FloatBound {
                                    atom: target.clone(),
                                    constraint: super::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = self.float_bound_to_atom(env, dbm, hi_b)
                            {
                                dbm.assume(&super::dbm::ProofPred::FloatBound {
                                    atom: target.clone(),
                                    constraint: if *inclusive {
                                        super::dbm::FloatConstraint::Le
                                    } else {
                                        super::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: false,
                                });
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn constrain_len_expr(&self, env: &Env, dbm: &mut Dbm, target: &Atom, expr: ExprId) {
        if dbm.unsat {
            return;
        }
        dbm.add_le(Atom::Zero, target.clone(), 0);
        if let Some(n) = self.literal_collection_len(env, expr) {
            dbm.add_eq(target.clone(), Atom::Zero, n as i128);
            return;
        }
        if let Some(place) = self.resolve_place(env, expr) {
            dbm.add_eq(target.clone(), Atom::Len(place), 0);
            if let Some(ty) = self.types.get(&self.ast(env.file).expr(expr).span).cloned()
                && let Ty::Refined(_, refs) = self.normalize(&ty)
            {
                let subj = LinExpr::Pos {
                    atom: target.clone(),
                    offset: 0,
                };
                for r in &refs {
                    if let super::TypeRefinement::ArrayLen { lo, hi, inclusive } = r {
                        if let Some(lo_b) = lo
                            && let Some(lo_lin) = self.bound_expr_to_lin(env, dbm, lo_b)
                            && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                        {
                            dbm.assume(&pred);
                        }
                        if let Some(hi_b) = hi
                            && let Some(hi_lin) = self.bound_expr_to_lin(env, dbm, hi_b)
                            && let Some(pred) = LinExpr::compare(
                                if *inclusive { "<=" } else { "<" },
                                subj.clone(),
                                hi_lin,
                            )
                        {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
            return;
        }
        if let Some(ty) = self.types.get(&self.ast(env.file).expr(expr).span).cloned()
            && let Ty::Refined(_, refs) = self.normalize(&ty)
        {
            let subj = LinExpr::Pos {
                atom: target.clone(),
                offset: 0,
            };
            for r in &refs {
                if let super::TypeRefinement::ArrayLen { lo, hi, inclusive } = r {
                    if let Some(lo_b) = lo
                        && let Some(lo_lin) = self.bound_expr_to_lin(env, dbm, lo_b)
                        && let Some(pred) = LinExpr::compare("<=", lo_lin, subj.clone())
                    {
                        dbm.assume(&pred);
                    }
                    if let Some(hi_b) = hi
                        && let Some(hi_lin) = self.bound_expr_to_lin(env, dbm, hi_b)
                        && let Some(pred) = LinExpr::compare(
                            if *inclusive { "<=" } else { "<" },
                            subj.clone(),
                            hi_lin,
                        )
                    {
                        dbm.assume(&pred);
                    }
                }
            }
        }
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Path(_) => {
                if let Some((_, Intrinsic::Pre, val_args)) =
                    self.erased_type_fn_call(env.file, expr)
                    && let [arg] = val_args.as_slice()
                    && let Some(place) = self.resolve_place(env, *arg)
                {
                    dbm.add_eq(target.clone(), Atom::EntryLen(place), 0);
                }
            }
            Expr::Wrap { args, .. } => {
                if let [arg] = args.as_slice() {
                    self.constrain_len_expr(env, dbm, target, arg.value);
                }
            }
            Expr::Raw(base) => {
                self.constrain_len_expr(env, dbm, target, *base);
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                    && let Some(place) = self.resolve_place(env, arg.value)
                {
                    dbm.add_eq(target.clone(), Atom::EntryLen(place), 0);
                    return;
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
                    && let [arg] = args.as_slice()
                {
                    self.constrain_len_expr(env, dbm, target, arg.value);
                    return;
                }
                if let Some(proofs) = env.refinements.call_proofs.get(&expr) {
                    for cp in proofs {
                        if cp.is_payload {
                            continue;
                        }
                        if let Some(pred) = cp.pred.map_atoms(&mut |ra| match ra {
                            ReturnAtom::SubjectLen(p) if p.is_empty() => Some(target.clone()),
                            ReturnAtom::Caller(a) => Some(a.clone()),
                            _ => None,
                        }) {
                            dbm.assume(&pred);
                        }
                    }
                }
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                if let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = ast.expr(*index).value
                {
                    self.constrain_slice_len(env, dbm, target, *base, start, end, inclusive, false);
                }
            }
            Expr::Block { statements, .. } => {
                if let Some(&last) = statements.last()
                    && let StmtKind::Expr(tail) = ast.stmt(last).value.kind
                {
                    self.constrain_len_expr(env, dbm, target, tail);
                }
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn constrain_slice_len(
        &self,
        env: &Env,
        dbm: &mut Dbm,
        target: &Atom,
        base: ExprId,
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
        assume_valid: bool,
    ) {
        if dbm.unsat {
            return;
        }
        let base_len = if let Some(p) = self.resolve_place(env, base) {
            let a = Atom::Len(p);
            dbm.ensure_atom(a.clone());
            a
        } else if let Some(n) = self.literal_collection_len(env, base) {
            let t = dbm.fresh_temp();
            dbm.add_eq(t.clone(), Atom::Zero, n as i128);
            t
        } else {
            let t = dbm.fresh_temp();
            self.constrain_len_expr(env, dbm, &t, base);
            t
        };
        let lo_atom = match start {
            Some(lo) => self.expr_to_atom(env, dbm, lo),
            None => Atom::Zero,
        };
        let hi_atom = match end {
            Some(hi) => self.expr_to_atom(env, dbm, hi),
            None => base_len.clone(),
        };
        let bonus: i128 = i128::from(inclusive);
        // Soundness guard: only assert slice length equality when bounds are valid in `dbm`
        // (or already validated at runtime by `Some(sub)` unwrap of `xs?[a..b]`).
        // This prevents an ill-typed/out-of-bounds slice from poisoning `dbm.unsat`!
        let valid = if assume_valid {
            dbm.add_le(Atom::Zero, lo_atom.clone(), 0);
            dbm.add_le(lo_atom.clone(), hi_atom.clone(), 0);
            dbm.add_le(
                hi_atom.clone(),
                base_len.clone(),
                if inclusive { -1 } else { 0 },
            );
            !dbm.unsat
        } else {
            dbm.is_nonneg(&lo_atom)
                && dbm.entails_le(&lo_atom, &hi_atom, 0)
                && dbm.entails_le(&hi_atom, &base_len, if inclusive { -1 } else { 0 })
        };
        if !valid {
            return;
        }
        dbm.add_le(target.clone(), base_len.clone(), 0);
        if let (Some(c_lo), Some(c_hi)) = (dbm.exact(&lo_atom), dbm.exact(&hi_atom))
            && let Some(len) = c_hi.checked_sub(c_lo).and_then(|d| d.checked_add(bonus))
            && len >= 0
        {
            dbm.add_eq(target.clone(), Atom::Zero, len);
        } else if lo_atom == Atom::Zero && !inclusive {
            dbm.add_eq(target.clone(), hi_atom.clone(), 0);
        } else if let Some(c_lo) = dbm.exact(&lo_atom)
            && let Some(offset) = bonus.checked_sub(c_lo)
        {
            dbm.add_eq(target.clone(), hi_atom.clone(), offset);
        } else {
            dbm.add_diff_eq(target.clone(), hi_atom.clone(), lo_atom.clone(), bonus);
            if let Some(d_ub) = dbm.diff_ub(&hi_atom, &lo_atom)
                && let Some(u) = d_ub.checked_add(bonus)
            {
                dbm.add_le(target.clone(), Atom::Zero, u);
            }
            if let Some(d_lb) = dbm.diff_ub(&lo_atom, &hi_atom)
                && let Some(l) = d_lb.checked_sub(bonus)
            {
                dbm.add_le(Atom::Zero, target.clone(), l);
            }
        }
    }

    pub(super) fn is_proved_map_index(
        &self,
        env: &Env,
        base_expr: Option<ExprId>,
        key_expr: ExprId,
    ) -> bool {
        if env.refinements.dbm.unsat {
            return true;
        }
        let Some(base_expr) = base_expr else {
            return false;
        };
        let Some(base_place) = self.resolve_place(env, base_expr) else {
            return false;
        };
        let mut scratch = env.refinements.dbm.clone();
        let Some(key_atom) = self.key_expr_to_atom(env, &mut scratch, key_expr) else {
            return false;
        };
        scratch.entails_contains(&Atom::Val(base_place), &key_atom)
    }

    // -------------------------------------------------------------------------
    // Proof Queries (used by `/`, `%`, `<<`, `>>`, `xs[i]`, `s[lo..hi]`)
    // -------------------------------------------------------------------------

    pub(super) fn is_proved_nonzero(&self, env: &Env, expr: ExprId) -> bool {
        let mut scratch = env.refinements.dbm.clone();
        let t = self.expr_to_atom(env, &mut scratch, expr);
        scratch.is_nonzero(&t)
    }

    pub(super) fn is_proved_nonneg(&self, env: &Env, expr: ExprId) -> bool {
        let mut scratch = env.refinements.dbm.clone();
        let t = self.expr_to_atom(env, &mut scratch, expr);
        scratch.is_nonneg(&t)
    }

    pub(super) fn is_proved_small_shift(&self, env: &Env, expr: ExprId) -> bool {
        let mut scratch = env.refinements.dbm.clone();
        let t = self.expr_to_atom(env, &mut scratch, expr);
        scratch.is_nonneg(&t) && scratch.entails_le(&t, &Atom::Zero, 64)
    }

    pub(super) fn is_proved_index(
        &self,
        env: &Env,
        base_expr: Option<ExprId>,
        index: ExprId,
    ) -> bool {
        let Some(base_expr) = base_expr else {
            return false;
        };
        let mut scratch = env.refinements.dbm.clone();
        let idx = self.expr_to_atom(env, &mut scratch, index);
        if !scratch.is_nonneg(&idx) {
            return false;
        }
        let len_atom = if let Some(n) = self.literal_collection_len(env, base_expr) {
            let t = scratch.fresh_temp();
            scratch.add_eq(t.clone(), Atom::Zero, n as i128);
            t
        } else if let Some(p) = self.resolve_place(env, base_expr) {
            let a = Atom::Len(p);
            scratch.ensure_atom(a.clone());
            a
        } else {
            let t = scratch.fresh_temp();
            self.constrain_len_expr(env, &mut scratch, &t, base_expr);
            t
        };
        scratch.entails_le(&idx, &len_atom, -1)
    }

    pub(super) fn is_proved_slice(
        &self,
        env: &Env,
        base_expr: Option<ExprId>,
        range_expr: ExprId,
    ) -> bool {
        let Some(base_expr) = base_expr else {
            return false;
        };
        let Expr::Range {
            start,
            end,
            inclusive,
        } = self.ast(env.file).expr(range_expr).value
        else {
            return false;
        };
        let mut scratch = env.refinements.dbm.clone();
        let len_atom = if let Some(n) = self.literal_collection_len(env, base_expr) {
            let t = scratch.fresh_temp();
            scratch.add_eq(t.clone(), Atom::Zero, n as i128);
            t
        } else if let Some(p) = self.resolve_place(env, base_expr) {
            let a = Atom::Len(p);
            scratch.ensure_atom(a.clone());
            a
        } else {
            let t = scratch.fresh_temp();
            self.constrain_len_expr(env, &mut scratch, &t, base_expr);
            t
        };
        match (start, end, inclusive) {
            (None, None, false) => true,
            (None, Some(hi), false) => {
                let h = self.expr_to_atom(env, &mut scratch, hi);
                scratch.is_nonneg(&h) && scratch.entails_le(&h, &len_atom, 0)
            }
            (None, Some(hi), true) => {
                let h = self.expr_to_atom(env, &mut scratch, hi);
                scratch.is_nonneg(&h) && scratch.entails_le(&h, &len_atom, -1)
            }
            (Some(lo), None, false) => {
                let l = self.expr_to_atom(env, &mut scratch, lo);
                scratch.is_nonneg(&l) && scratch.entails_le(&l, &len_atom, 0)
            }
            (Some(lo), Some(hi), false) => {
                let l = self.expr_to_atom(env, &mut scratch, lo);
                let h = self.expr_to_atom(env, &mut scratch, hi);
                scratch.is_nonneg(&l)
                    && scratch.entails_le(&l, &h, 0)
                    && scratch.entails_le(&h, &len_atom, 0)
            }
            (Some(lo), Some(hi), true) => {
                let l = self.expr_to_atom(env, &mut scratch, lo);
                let h = self.expr_to_atom(env, &mut scratch, hi);
                scratch.is_nonneg(&l)
                    && scratch.entails_le(&l, &h, 0)
                    && scratch.entails_le(&h, &len_atom, -1)
            }
            _ => false,
        }
    }

    // -------------------------------------------------------------------------
    // Bindings, Patterns, `match` Arms & Runtime Guards
    // -------------------------------------------------------------------------

    pub(super) fn seed_binding_proofs(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value: Option<ExprId>,
        _is_var: bool,
    ) {
        let Some(expr) = value else { return };
        self.seed_pattern_proofs(env, pattern, expr);
    }

    pub(super) fn seed_pattern_proofs(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value_expr: ExprId,
    ) {
        let ast = self.ast(env.file);
        match &ast.pattern(pattern).value {
            Pattern::Binding(_, name) => {
                let Some(id) = self.resolve(name.span) else {
                    return;
                };
                let target = Place::local(id);
                self.invalidate_place_proofs(env, &target);
                self.seed_place_from_expr(env, &target, value_expr);
            }
            Pattern::Slice { elements, .. } => {
                let fixed = elements
                    .iter()
                    .filter(|item| !matches!(ast.pattern(**item).value, Pattern::Rest(_)))
                    .count();
                let has_rest = elements
                    .iter()
                    .any(|&item| matches!(ast.pattern(item).value, Pattern::Rest(_)));
                let src_len = if let Some(coll) = self.resolve_place(env, value_expr) {
                    let a = Atom::Len(coll);
                    env.refinements.dbm.ensure_atom(a.clone());
                    a
                } else {
                    let mut dbm = env.refinements.dbm.clone();
                    let t = dbm.fresh_temp();
                    self.constrain_len_expr(env, &mut dbm, &t, value_expr);
                    env.refinements.dbm = dbm;
                    t
                };
                if has_rest {
                    env.refinements
                        .dbm
                        .add_le(Atom::Zero, src_len.clone(), -(fixed as i128));
                } else {
                    env.refinements
                        .dbm
                        .add_eq(src_len.clone(), Atom::Zero, fixed as i128);
                }
                for &elem in elements {
                    if let Pattern::Rest(Some(rest_name)) = &ast.pattern(elem).value
                        && let Some(rest_id) = self.resolve(rest_name.span)
                    {
                        let rest_len = Atom::Len(Place::local(rest_id));
                        // Exact: `len(rest) == len(src) - fixed`!
                        env.refinements
                            .dbm
                            .add_eq(rest_len, src_len.clone(), -(fixed as i128));
                    }
                }
                env.refinements.dbm.forget_temps();
            }
            Pattern::Literal(lit) => {
                if let Some(p) = self.resolve_place(env, value_expr) {
                    match super::literal(lit) {
                        Ok(Value::Int(n)) => {
                            if let Some(c) = n.to_i128() {
                                env.refinements.dbm.add_eq(Atom::Val(p), Atom::Zero, c);
                            }
                        }
                        Ok(Value::Bool(b)) => {
                            env.refinements.dbm.add_bool(p, b);
                        }
                        _ => {}
                    }
                }
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                let mut dbm = std::mem::take(&mut env.refinements.dbm);
                self.relate_range_in_dbm(env, &mut dbm, value_expr, *start, *end, *inclusive, true);
                env.refinements.dbm = dbm;
            }
            Pattern::Constructor(path, items_opt) => {
                if items_opt.is_none() && self.subset_tags.contains_key(&ast.pattern(pattern).span)
                {
                    return;
                }
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                if tag_name == Some("None") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let mut dbm = std::mem::take(&mut env.refinements.dbm);
                        if let Some(k_atom) = self.key_expr_to_atom(env, &mut dbm, index) {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                        env.refinements.dbm = dbm;
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                    {
                        env.refinements.dbm.unsat = true;
                    }
                } else if tag_name == Some("Some") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let mut dbm = std::mem::take(&mut env.refinements.dbm);
                        if let Some(k_atom) = self.key_expr_to_atom(env, &mut dbm, index) {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        }
                        env.refinements.dbm = dbm;
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                    {
                        env.refinements.dbm.unsat = true;
                    }
                }
                if let Some(items) = items_opt
                    && matches!(tag_name, Some("Some" | "Ok"))
                    && let [inner_pat] = items.as_slice()
                    && let Pattern::Binding(_, name) = &ast.pattern(*inner_pat).value
                    && let Some(id) = self.resolve(name.span)
                {
                    let target = Place::local(id);
                    self.apply_call_proof_to_place(env, &target, value_expr, true);
                    // Safe slice unwrap `Some(sub) = xs?[a..b]`: seed exact slice length!
                    if tag_name == Some("Some")
                        && let Expr::Index {
                            base,
                            index,
                            safe: true,
                        } = &ast.expr(value_expr).value
                        && let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = ast.expr(*index).value
                    {
                        let mut dbm = std::mem::take(&mut env.refinements.dbm);
                        self.constrain_slice_len(
                            env,
                            &mut dbm,
                            &Atom::Len(target.clone()),
                            *base,
                            start,
                            end,
                            inclusive,
                            true,
                        );
                        dbm.forget_temps();
                        env.refinements.dbm = dbm;
                    }
                    if let Expr::Call { callee, args } = &ast.expr(value_expr).value
                        && let Expr::Path(cp) = &ast.expr(*callee).value
                        && cp
                            .segments
                            .last()
                            .is_some_and(|s| matches!(s.name.value.as_str(), "Some" | "Ok"))
                        && let [arg] = args.as_slice()
                    {
                        self.seed_place_from_expr(env, &target, arg.value);
                    }
                }
            }
            Pattern::Wrap(path, items) => {
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                if tag_name == Some("Some") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let mut dbm = std::mem::take(&mut env.refinements.dbm);
                        if let Some(k_atom) = self.key_expr_to_atom(env, &mut dbm, index) {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        }
                        env.refinements.dbm = dbm;
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                    {
                        env.refinements.dbm.unsat = true;
                    }
                }
                if matches!(tag_name, Some("Some" | "Ok"))
                    && let [inner_pat] = items.as_slice()
                    && let Pattern::Binding(_, name) = &ast.pattern(*inner_pat).value
                    && let Some(id) = self.resolve(name.span)
                {
                    let target = Place::local(id);
                    self.apply_call_proof_to_place(env, &target, value_expr, true);
                    if tag_name == Some("Some")
                        && let Expr::Index {
                            base,
                            index,
                            safe: true,
                        } = &ast.expr(value_expr).value
                        && let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = ast.expr(*index).value
                    {
                        let mut dbm = std::mem::take(&mut env.refinements.dbm);
                        self.constrain_slice_len(
                            env,
                            &mut dbm,
                            &Atom::Len(target.clone()),
                            *base,
                            start,
                            end,
                            inclusive,
                            true,
                        );
                        dbm.forget_temps();
                        env.refinements.dbm = dbm;
                    }
                    // Also handle direct `Some(v)` / `Ok(v)` literal expressions.
                    if let Expr::Call { callee, args } = &ast.expr(value_expr).value
                        && let Expr::Path(cp) = &ast.expr(*callee).value
                        && cp
                            .segments
                            .last()
                            .is_some_and(|s| matches!(s.name.value.as_str(), "Some" | "Ok"))
                        && let [arg] = args.as_slice()
                    {
                        self.seed_place_from_expr(env, &target, arg.value);
                    }
                } else if let [inner_pat] = items.as_slice()
                    && let Some(mut p) = self.resolve_place(env, value_expr)
                {
                    p.path.push("#inner".to_owned());
                    if let Pattern::Binding(_, name) = &ast.pattern(*inner_pat).value
                        && let Some(id) = self.resolve(name.span)
                    {
                        let dst = Place::local(id);
                        env.refinements
                            .dbm
                            .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(p.clone()));
                        env.refinements
                            .dbm
                            .copy_atom_eq(Atom::Len(dst), Atom::Len(p));
                    }
                }
            }
            Pattern::Tuple(items) => {
                let items = items.clone();
                if let Expr::Tuple(vals) = self.ast(env.file).expr(value_expr).value.clone() {
                    for (pat_i, val_i) in items.into_iter().zip(vals) {
                        self.seed_pattern_proofs(env, pat_i, val_i);
                    }
                } else if let Some(base) = self.resolve_place(env, value_expr) {
                    let ast = self.ast(env.file);
                    for (i, pat_i) in items.into_iter().enumerate() {
                        if let Pattern::Binding(_, name) = &ast.pattern(pat_i).value
                            && let Some(id) = self.resolve(name.span)
                        {
                            let mut sub = base.clone();
                            sub.path.push(i.to_string());
                            let dst = Place::local(id);
                            env.refinements
                                .dbm
                                .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(sub.clone()));
                            env.refinements
                                .dbm
                                .copy_atom_eq(Atom::Len(dst), Atom::Len(sub));
                        }
                    }
                }
            }
            Pattern::Record { fields, .. } => {
                if let Some(base) = self.resolve_place(env, value_expr) {
                    for field in fields {
                        let sub_pat = field.pattern;
                        let target_id = if let Some(sp) = sub_pat {
                            match &ast.pattern(sp).value {
                                Pattern::Binding(_, name) => self.resolve(name.span),
                                _ => None,
                            }
                        } else {
                            self.resolve(field.name.span)
                        };
                        if let Some(id) = target_id {
                            let mut sub = base.clone();
                            sub.path.push(field.name.value.clone());
                            let dst = Place::local(id);
                            env.refinements
                                .dbm
                                .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(sub.clone()));
                            env.refinements
                                .dbm
                                .copy_atom_eq(Atom::Len(dst), Atom::Len(sub));
                        }
                    }
                }
            }
            Pattern::Typed { pattern, ty } => {
                let inner_pat = *pattern;
                let ty_id = *ty;
                self.seed_pattern_proofs(env, inner_pat, value_expr);
                let mut local = env.clone();
                local.shadow = true;
                let target_ty = self.type_expr(&mut local, ty_id);
                let target_norm = self.normalize(&target_ty);
                if let Pattern::Binding(_, name) = &self.ast(env.file).pattern(inner_pat).value
                    && let Some(id) = self.resolve(name.span)
                {
                    let place = Place::local(id);
                    self.seed_ty_refinements(env, &place, &target_norm);
                }
                if let Some(val_place) = self.resolve_place(env, value_expr) {
                    self.seed_ty_refinements(env, &val_place, &target_norm);
                }
            }
            Pattern::Or(alts) => {
                let alts = alts.clone();
                let mut acc: Option<Dbm> = None;
                for alt in alts {
                    let mut branch = env.clone();
                    self.seed_pattern_proofs(&mut branch, alt, value_expr);
                    acc = Some(match acc {
                        None => branch.refinements.dbm,
                        Some(cur) => Dbm::join(&cur, &branch.refinements.dbm),
                    });
                }
                if let Some(joined) = acc {
                    env.refinements.dbm = joined;
                }
            }
            _ => {}
        }
    }

    /// Negate an unguarded pattern onto `env` for subsequent `match` arms (or `if let ... else`).
    pub(super) fn negate_pattern_proofs(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value_expr: ExprId,
    ) {
        let ast = self.ast(env.file);
        match &ast.pattern(pattern).value {
            Pattern::Literal(lit) => {
                if let Some(p) = self.resolve_place(env, value_expr) {
                    match super::literal(lit) {
                        Ok(Value::Int(n)) => {
                            if let Some(c) = n.to_i128() {
                                env.refinements.dbm.add_ne(Atom::Val(p), Atom::Zero, c);
                            }
                        }
                        Ok(Value::Bool(b)) => {
                            env.refinements.dbm.add_bool(p, !b);
                        }
                        _ => {}
                    }
                }
            }
            Pattern::Constructor(path, items_opt) => {
                if items_opt.is_none() && self.subset_tags.contains_key(&ast.pattern(pattern).span)
                {
                    return;
                }
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                let inner_irrefutable = items_opt.as_ref().is_none_or(|items| {
                    items.iter().all(|&p| {
                        matches!(
                            ast.pattern(p).value,
                            Pattern::Wildcard | Pattern::Binding(_, _)
                        )
                    })
                });
                if inner_irrefutable {
                    if tag_name == Some("None") {
                        if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                            && let Some(c_place) = self.resolve_place(env, base)
                        {
                            let mut dbm = std::mem::take(&mut env.refinements.dbm);
                            if let Some(k_atom) = self.key_expr_to_atom(env, &mut dbm, index) {
                                dbm.add_contains(Atom::Val(c_place), k_atom);
                            }
                            env.refinements.dbm = dbm;
                        } else if let Some(opt_place) = self.place(env, value_expr)
                            && env
                                .refinements
                                .options
                                .get(&opt_place)
                                .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                        {
                            env.refinements.dbm.unsat = true;
                        }
                    } else if tag_name == Some("Some") {
                        if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                            && let Some(c_place) = self.resolve_place(env, base)
                        {
                            let mut dbm = std::mem::take(&mut env.refinements.dbm);
                            if let Some(k_atom) = self.key_expr_to_atom(env, &mut dbm, index) {
                                dbm.add_not_contains(Atom::Val(c_place), k_atom);
                            }
                            env.refinements.dbm = dbm;
                        } else if let Some(opt_place) = self.place(env, value_expr)
                            && env
                                .refinements
                                .options
                                .get(&opt_place)
                                .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                        {
                            env.refinements.dbm.unsat = true;
                        }
                    }
                }
            }
            Pattern::Wrap(path, items) => {
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                let inner_irrefutable = items.iter().all(|&p| {
                    matches!(
                        ast.pattern(p).value,
                        Pattern::Wildcard | Pattern::Binding(_, _)
                    )
                });
                if inner_irrefutable && tag_name == Some("Some") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let mut dbm = std::mem::take(&mut env.refinements.dbm);
                        if let Some(k_atom) = self.key_expr_to_atom(env, &mut dbm, index) {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                        env.refinements.dbm = dbm;
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                    {
                        env.refinements.dbm.unsat = true;
                    }
                }
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                let mut dbm = std::mem::take(&mut env.refinements.dbm);
                self.relate_range_in_dbm(
                    env, &mut dbm, value_expr, *start, *end, *inclusive, false,
                );
                env.refinements.dbm = dbm;
            }
            Pattern::Slice { elements, .. } => {
                let fixed = elements
                    .iter()
                    .filter(|item| !matches!(ast.pattern(**item).value, Pattern::Rest(_)))
                    .count();
                let has_rest = elements
                    .iter()
                    .any(|&item| matches!(ast.pattern(item).value, Pattern::Rest(_)));
                let all_elem_irrefutable = elements.iter().all(|&item| {
                    matches!(
                        ast.pattern(item).value,
                        Pattern::Wildcard | Pattern::Binding(_, _) | Pattern::Rest(_)
                    )
                });
                if all_elem_irrefutable && let Some(coll) = self.resolve_place(env, value_expr) {
                    if !has_rest && fixed == 0 {
                        // Negating empty slice `[]` => `len(xs) != 0` => unit-propagates to `len(xs) >= 1`!
                        env.refinements.dbm.add_ne(Atom::Len(coll), Atom::Zero, 0);
                    } else if has_rest && fixed >= 1 {
                        // Negating `[a, ..rest]` => `len(xs) <= fixed - 1`!
                        env.refinements.dbm.add_le(
                            Atom::Len(coll),
                            Atom::Zero,
                            (fixed - 1) as i128,
                        );
                    }
                }
            }
            Pattern::Typed { pattern: inner, ty } => {
                let inner_irrefutable = matches!(
                    ast.pattern(*inner).value,
                    Pattern::Wildcard | Pattern::Binding(_, _)
                );
                if inner_irrefutable {
                    let ty_id = *ty;
                    let mut local = env.clone();
                    local.shadow = true;
                    let resolved = self.type_expr(&mut local, ty_id);
                    let norm = self.normalize(&resolved);
                    self.negate_ty_refinement_proofs(env, value_expr, &norm);
                }
            }
            Pattern::Or(alts) => {
                let alts = alts.clone();
                for alt in alts {
                    self.negate_pattern_proofs(env, alt, value_expr);
                }
            }
            _ => {}
        }
    }

    fn negate_ty_refinement_proofs(&mut self, env: &mut Env, value_expr: ExprId, norm: &Ty) {
        match norm {
            Ty::Literal(Value::Int(n)) => {
                if let Some(p) = self.resolve_place(env, value_expr)
                    && let Some(c) = n.to_i128()
                {
                    env.refinements.dbm.add_ne(Atom::Val(p), Atom::Zero, c);
                }
            }
            Ty::Literal(Value::Bool(b)) => {
                if let Some(p) = self.resolve_place(env, value_expr) {
                    env.refinements.dbm.add_bool(p, !b);
                }
            }
            Ty::Refined(base, refs) => {
                if refs.is_empty() {
                    self.negate_ty_refinement_proofs(env, value_expr, base);
                    return;
                }
                // Only negate single-refinement types directly (negating A && B is !A || !B).
                if refs.len() == 1
                    && matches!(
                        base.as_ref(),
                        Ty::Int | Ty::F64 | Ty::Bool | Ty::Str | Ty::Bytes | Ty::Array(_)
                    )
                    && let Some(r) = refs.first()
                {
                    match r {
                        super::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env, &mut scratch, value_expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            let mut disj = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                && let Some(p) = LinExpr::compare("<", subj.clone(), lo_lin)
                            {
                                disj.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) =
                                    self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { ">" } else { ">=" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                disj.push(p);
                            }
                            if !disj.is_empty() {
                                scratch.assume(&super::dbm::ProofPred::or(disj));
                                scratch.forget_temps();
                                env.refinements.dbm = scratch;
                            }
                        }
                        super::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let mut scratch = env.refinements.dbm.clone();
                            let val_atom = self.expr_to_atom(env, &mut scratch, value_expr);
                            let mut disj = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(rhs) = self.float_bound_to_atom(env, &mut scratch, lo_b)
                            {
                                disj.push(super::dbm::ProofPred::FloatBound {
                                    atom: val_atom.clone(),
                                    constraint: super::dbm::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: true,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = self.float_bound_to_atom(env, &mut scratch, hi_b)
                            {
                                disj.push(super::dbm::ProofPred::FloatBound {
                                    atom: val_atom,
                                    constraint: if *inclusive {
                                        super::dbm::FloatConstraint::Le
                                    } else {
                                        super::dbm::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: true,
                                });
                            }
                            if !disj.is_empty() {
                                scratch.assume(&super::dbm::ProofPred::or(disj));
                                scratch.forget_temps();
                                env.refinements.dbm = scratch;
                            }
                        }
                        super::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            if let Some(p) = self.resolve_place(env, value_expr) {
                                let mut scratch = env.refinements.dbm.clone();
                                let subj = LinExpr::Pos {
                                    atom: Atom::Len(p),
                                    offset: 0,
                                };
                                let mut disj = Vec::new();
                                if let Some(lo_b) = lo
                                    && let Some(lo_lin) =
                                        self.bound_expr_to_lin(env, &mut scratch, lo_b)
                                    && let Some(pred) = LinExpr::compare("<", subj.clone(), lo_lin)
                                {
                                    disj.push(pred);
                                }
                                if let Some(hi_b) = hi
                                    && let Some(hi_lin) =
                                        self.bound_expr_to_lin(env, &mut scratch, hi_b)
                                    && let Some(pred) = LinExpr::compare(
                                        if *inclusive { ">" } else { ">=" },
                                        subj,
                                        hi_lin,
                                    )
                                {
                                    disj.push(pred);
                                }
                                if !disj.is_empty() {
                                    scratch.assume(&super::dbm::ProofPred::or(disj));
                                    scratch.forget_temps();
                                    env.refinements.dbm = scratch;
                                }
                            }
                        }
                        super::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            ..
                        } => {
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(super::proofs::ProofArgVal::Expr(value_expr));
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                let mut scratch = env.refinements.dbm.clone();
                                if let Ok(Some(pred)) = self.lower_and_instantiate_proof(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                ) {
                                    let neg = pred.negate();
                                    scratch.assume(&neg);
                                    scratch.forget_temps();
                                    env.refinements.dbm = scratch;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn seed_place_from_expr(&self, env: &mut Env, target: &Place, expr: ExprId) {
        // 1. Direct call postcondition proofs (`-> new []Cell |> Len(1)`, `-> new Shelf |> HasRows`, etc.).
        self.apply_call_proof_to_place(env, target, expr, false);

        // 2. If `expr` is `?` propagation on a fallible call (`let x = f()?`), seed payload proof!
        let ast = self.ast(env.file);
        if let Expr::Unary { op, value } = &ast.expr(expr).value
            && op.value == "?"
        {
            self.apply_call_proof_to_place(env, target, *value, true);
        }

        // 3. Composite structural seeding (tuples, records, wrap::(...), arrays, str, bytes).
        self.seed_composite_from_expr(env, target, expr);

        // 4. Scalar `int` value seeding (only when `expr` is integer-typed).
        if self.is_int_expr(env, expr) {
            let val_atom = Atom::Val(target.clone());
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let t = dbm.fresh_temp();
            self.constrain_expr(env, &mut dbm, &t, expr);
            if let Some((f1, f2)) = dbm.find_prod_eq(&t) {
                dbm.add_prod_eq(val_atom.clone(), f1, f2);
            }
            dbm.add_eq(val_atom, t.clone(), 0);
            dbm.project_out(|a| *a == t);
            env.refinements.dbm = dbm;
        } else {
            // 5. Isolated `f64` literal / copy seeding.
            let val_atom = Atom::Val(target.clone());
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            if let Some(src_place) = self.resolve_place(env, expr) {
                dbm.copy_float_facts(&val_atom, &Atom::Val(src_place));
            } else if let Some(Atom::KeyConst(KeyConst::F64(bits))) =
                self.key_expr_to_atom(env, &mut dbm, expr)
            {
                let v = f64::from_bits(bits);
                let c_atom = Atom::KeyConst(KeyConst::F64(bits));
                if v.is_finite() {
                    dbm.add_float_bound(val_atom.clone(), FloatConstraint::Finite, None, false);
                } else if !v.is_nan() {
                    dbm.add_float_bound(val_atom.clone(), FloatConstraint::NonNaN, None, false);
                }
                if !v.is_nan() {
                    if v != 0.0 {
                        dbm.add_float_bound(
                            val_atom.clone(),
                            FloatConstraint::NonZero,
                            None,
                            false,
                        );
                    }
                    dbm.add_float_bound(
                        val_atom.clone(),
                        FloatConstraint::Ge,
                        Some(&c_atom),
                        false,
                    );
                    dbm.add_float_bound(val_atom, FloatConstraint::Le, Some(&c_atom), false);
                }
            }
            env.refinements.dbm = dbm;
        }
    }

    fn seed_composite_from_expr(&self, env: &mut Env, prefix: &Place, expr: ExprId) {
        let ast = self.ast(env.file);
        // Seed length if `expr` has known collection/str/bytes length.
        let expr_span = ast.expr(expr).span;
        let maybe_len_target = match self.types.get(&expr_span) {
            Some(ty) => {
                matches!(
                    ty,
                    Ty::Array(_) | Ty::Str | Ty::Bytes | Ty::Map(..) | Ty::Unknown | Ty::Infer(_)
                ) || ty.as_set(self.hir).is_some()
            }
            None => matches!(
                &ast.expr(expr).value,
                Expr::Array(_) | Expr::Literal(_) | Expr::Index { .. } | Expr::Call { .. }
            ),
        };
        if maybe_len_target {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let direct_slice = matches!(&ast.expr(expr).value, Expr::Index { safe: false, .. });
            if direct_slice {
                // Constrain `Atom::Len(prefix)` directly so 3-variable `diff_eq` survives temp projection!
                let target_len = Atom::Len(prefix.clone());
                self.constrain_len_expr(env, &mut dbm, &target_len, expr);
                dbm.forget_temps();
            } else {
                let t = dbm.fresh_temp();
                self.constrain_len_expr(env, &mut dbm, &t, expr);
                // Only attach `Len(prefix)` if we learned something beyond `>= 0`.
                if dbm.lb(&t).is_some_and(|l| l > 0)
                    || dbm.ub(&t).is_some()
                    || self.resolve_place(env, expr).is_some()
                    || matches!(&ast.expr(expr).value, Expr::Array(_) | Expr::Literal(_))
                    || env.refinements.call_proofs.contains_key(&expr)
                {
                    dbm.add_eq(Atom::Len(prefix.clone()), t.clone(), 0);
                }
                dbm.project_out(|a| *a == t);
            }
            env.refinements.dbm = dbm;
        }
        // Copy membership facts across aliasing/cloning (`let m2 = m`, `let m2 = clone(m)`).
        if let Some(src_place) = self.resolve_place(env, expr) {
            env.refinements
                .dbm
                .copy_container_membership(&Atom::Val(prefix.clone()), &Atom::Val(src_place));
        } else if let Expr::Raw(base) = &ast.expr(expr).value
            && let Some(src_place) = self.resolve_place(env, *base)
        {
            env.refinements
                .dbm
                .copy_container_membership(&Atom::Val(prefix.clone()), &Atom::Val(src_place));
        } else if let Expr::Call { callee, args } = &ast.expr(expr).value
            && let Expr::Path(path) = &ast.expr(*callee).value
            && let Some(id) = self.resolve(path.span)
            && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
            && let [arg] = args.as_slice()
            && let Some(src_place) = self.resolve_place(env, arg.value)
        {
            env.refinements
                .dbm
                .copy_container_membership(&Atom::Val(prefix.clone()), &Atom::Val(src_place));
        }
        // Map literal membership & length seeding (`let m = ["a": 1, "b": 2]`).
        if let Expr::Map(entries) = &ast.expr(expr).value {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let len_atom = Atom::Len(prefix.clone());
            if entries.is_empty() {
                dbm.add_eq(len_atom.clone(), Atom::Zero, 0);
            } else {
                dbm.add_le(Atom::Zero, len_atom.clone(), -1);
                dbm.add_le(len_atom.clone(), Atom::Zero, entries.len() as i128);
            }
            let allow_seed = !self.container_key_contains_f64(env, expr);
            let mut distinct_consts = HashSet::new();
            let mut all_distinct_consts = true;
            for &(k_expr, _) in entries {
                if let Some(k_atom) = self.key_expr_to_atom(env, &mut dbm, k_expr) {
                    if let Atom::KeyConst(ref kc) = k_atom {
                        if !distinct_consts.insert(kc.clone()) {
                            all_distinct_consts = false;
                        }
                    } else {
                        all_distinct_consts = false;
                    }
                    if allow_seed {
                        dbm.add_contains(Atom::Val(prefix.clone()), k_atom);
                    }
                } else {
                    all_distinct_consts = false;
                }
            }
            if all_distinct_consts && !entries.is_empty() {
                dbm.add_eq(len_atom, Atom::Zero, distinct_consts.len() as i128);
            }
            env.refinements.dbm = dbm;
        }
        match &ast.expr(expr).value {
            Expr::Tuple(items) => {
                for (i, &item) in items.iter().enumerate() {
                    let mut sub = prefix.clone();
                    sub.path.push(i.to_string());
                    self.seed_place_from_expr(env, &sub, item);
                }
            }
            Expr::Record { fields, .. } => {
                for f in fields {
                    let mut sub = prefix.clone();
                    sub.path.push(f.name.value.clone());
                    if let Some(v) = f.value {
                        self.seed_place_from_expr(env, &sub, v);
                    } else if let Some(src) = self.resolve(f.name.span) {
                        let src_place = Place::local(src);
                        env.refinements
                            .dbm
                            .copy_atom_eq(Atom::Val(sub.clone()), Atom::Val(src_place.clone()));
                        env.refinements
                            .dbm
                            .copy_atom_eq(Atom::Len(sub), Atom::Len(src_place));
                    }
                }
            }
            Expr::Wrap { args, .. } => {
                if let [only] = args.as_slice() {
                    let mut sub = prefix.clone();
                    sub.path.push("#inner".to_owned());
                    self.seed_place_from_expr(env, &sub, only.value);
                }
            }
            _ => {}
        }
    }

    pub(super) fn loop_fallback_dbm(&self, env: &Env, base: &Dbm, body: ExprId) -> Dbm {
        self.loop_fallback_dbm_with_varying(env, base, body).0
    }

    pub(super) fn loop_fallback_dbm_with_varying(
        &self,
        env: &Env,
        base: &Dbm,
        body: ExprId,
    ) -> (Dbm, HashSet<DefinitionId>) {
        let mut mutated_vars = HashSet::new();
        let mut resized_colls = HashSet::new();
        let mut has_open = false;
        self.collect_loop_mutations(
            env,
            body,
            &mut mutated_vars,
            &mut resized_colls,
            &mut has_open,
        );
        let mut varying_outer = HashSet::new();
        varying_outer.extend(mutated_vars.iter().copied());
        varying_outer.extend(resized_colls.iter().copied());
        if has_open {
            for &id in &self.live {
                if !self.confined_locals.contains(&id) {
                    varying_outer.insert(id);
                }
            }
        }
        let mut nonneg_var_adds = Vec::new();
        for &var in &mutated_vars {
            if self.confined_locals.contains(&var)
                && base.is_nonneg(&Atom::Val(Place::local(var)))
                && self.var_only_nonneg_literal_adds(env, body, var)
            {
                nonneg_var_adds.push(var);
            }
        }
        let mut out = base.clone();
        for var in mutated_vars {
            out.forget_matching(|a| matches!(a, Atom::Val(p) if p.root == var));
        }
        for coll in resized_colls {
            out.forget_matching(|a| matches!(a, Atom::Len(p) | Atom::Val(p) if p.root == coll));
        }
        if has_open {
            out.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    self.live.contains(&p.root)
                        && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
                }
                _ => false,
            });
        }
        for var in nonneg_var_adds {
            out.add_le(Atom::Zero, Atom::Val(Place::local(var)), 0);
        }
        (out, varying_outer)
    }

    fn var_only_nonneg_literal_adds(&self, env: &Env, expr: ExprId, target: DefinitionId) -> bool {
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Binary { op, left, right } => {
                let is_assign = matches!(
                    op.value.as_str(),
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
                );
                if is_assign && self.place(env, *left).is_some_and(|p| p.root == target) {
                    if op.value != "+=" || self.is_indexed_subplace(env, *left) {
                        return false;
                    }
                    if self.nonneg_int_literal(env.file, *right).is_none() {
                        return false;
                    }
                }
                self.var_only_nonneg_literal_adds(env, *left, target)
                    && self.var_only_nonneg_literal_adds(env, *right, target)
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Member { base: value, .. }
            | Expr::Transfer {
                value: Some(value), ..
            } => self.var_only_nonneg_literal_adds(env, *value, target),
            Expr::Index { base, index, .. } => {
                self.var_only_nonneg_literal_adds(env, *base, target)
                    && self.var_only_nonneg_literal_adds(env, *index, target)
            }
            Expr::Range { start, end, .. } => {
                start.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
                    && end.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            Expr::In {
                value,
                target: in_target,
                ..
            } => {
                self.var_only_nonneg_literal_adds(env, *value, target)
                    && match in_target {
                        lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                            start.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
                                && end.is_none_or(|e| {
                                    self.var_only_nonneg_literal_adds(env, e, target)
                                })
                        }
                        lang_syntax::syntax::InTarget::Expr(e) => {
                            self.var_only_nonneg_literal_adds(env, *e, target)
                        }
                    }
            }
            Expr::Tuple(xs) | Expr::Array(xs) => xs
                .iter()
                .all(|&e| self.var_only_nonneg_literal_adds(env, e, target)),
            Expr::Record { fields, .. } => fields.iter().all(|f| {
                f.value
                    .is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }),
            Expr::Map(entries) => entries.iter().all(|(k, v)| {
                self.var_only_nonneg_literal_adds(env, *k, target)
                    && self.var_only_nonneg_literal_adds(env, *v, target)
            }),
            Expr::Call { callee, args } => {
                self.var_only_nonneg_literal_adds(env, *callee, target)
                    && args
                        .iter()
                        .all(|a| self.var_only_nonneg_literal_adds(env, a.value, target))
            }
            Expr::Wrap { args, .. } => args
                .iter()
                .all(|a| self.var_only_nonneg_literal_adds(env, a.value, target)),
            Expr::Pipeline {
                value, target: rhs, ..
            } => {
                self.var_only_nonneg_literal_adds(env, *value, target)
                    && self.var_only_nonneg_literal_adds(env, *rhs, target)
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                statements
                    .iter()
                    .all(|&s| self.stmt_only_nonneg_literal_adds(env, s, target))
                    && helpers
                        .iter()
                        .all(|&s| self.stmt_only_nonneg_literal_adds(env, s, target))
            }
            Expr::With {
                handlers,
                statements,
                helpers,
            } => {
                handlers
                    .iter()
                    .all(|h| self.var_only_nonneg_literal_adds(env, h.value, target))
                    && statements
                        .iter()
                        .all(|&s| self.stmt_only_nonneg_literal_adds(env, s, target))
                    && helpers
                        .iter()
                        .all(|&s| self.stmt_only_nonneg_literal_adds(env, s, target))
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.cond_only_nonneg_literal_adds(env, condition, target)
                    && self.var_only_nonneg_literal_adds(env, *yes, target)
                    && no.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            Expr::Match { value, arms, .. } => {
                self.var_only_nonneg_literal_adds(env, *value, target)
                    && arms.iter().all(|arm| {
                        arm.guard
                            .as_ref()
                            .is_none_or(|g| self.cond_only_nonneg_literal_adds(env, g, target))
                            && self.var_only_nonneg_literal_adds(env, arm.body, target)
                    })
            }
            Expr::GuardMatch { arms, helpers, .. } => {
                arms.iter().all(|arm| match arm {
                    lang_syntax::syntax::GuardArm::Wildcard(b) => {
                        self.var_only_nonneg_literal_adds(env, *b, target)
                    }
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        self.cond_only_nonneg_literal_adds(env, condition, target)
                            && self.var_only_nonneg_literal_adds(env, *body, target)
                    }
                }) && helpers
                    .iter()
                    .all(|&s| self.stmt_only_nonneg_literal_adds(env, s, target))
            }
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                inits
                    .iter()
                    .all(|init| self.var_only_nonneg_literal_adds(env, init.value, target))
                    && self.var_only_nonneg_literal_adds(env, *body, target)
                    && exit.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            Expr::RecurJump { args } => args
                .iter()
                .all(|a| self.var_only_nonneg_literal_adds(env, a.value, target)),
            Expr::Closure { body, .. } => self.var_only_nonneg_literal_adds(env, *body, target),
            Expr::Interpolated(parts) => parts.iter().all(|part| match part {
                lang_syntax::syntax::StringPart::Interpolation(e) => {
                    self.var_only_nonneg_literal_adds(env, *e, target)
                }
                lang_syntax::syntax::StringPart::Text(_) => true,
            }),
            Expr::Meta(v) => self.var_only_nonneg_literal_adds(env, *v, target),
            _ => true,
        }
    }

    fn cond_only_nonneg_literal_adds(
        &self,
        env: &Env,
        cond: &Condition,
        target: DefinitionId,
    ) -> bool {
        cond.items.iter().all(|item| match item {
            lang_syntax::syntax::ConditionItem::Expr(e)
            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                self.var_only_nonneg_literal_adds(env, *e, target)
            }
        })
    }

    fn stmt_only_nonneg_literal_adds(
        &self,
        env: &Env,
        stmt_id: StmtId,
        target: DefinitionId,
    ) -> bool {
        match &self.ast(env.file).stmt(stmt_id).value.kind {
            StmtKind::Binding {
                value, fallback, ..
            } => {
                value.is_none_or(|v| self.var_only_nonneg_literal_adds(env, v, target))
                    && fallback.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            StmtKind::Expr(value) | StmtKind::Defer(value) => {
                self.var_only_nonneg_literal_adds(env, *value, target)
            }
            StmtKind::WithExpr { desugared, .. } => {
                self.var_only_nonneg_literal_adds(env, *desugared, target)
            }
            StmtKind::Function(fun) => fun
                .body
                .is_none_or(|b| self.var_only_nonneg_literal_adds(env, b, target)),
            _ => true,
        }
    }

    pub(super) fn nonneg_int_literal(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> Option<i128> {
        let Expr::Literal(lit) = &self.ast(file).expr(expr).value else {
            return None;
        };
        if !matches!(
            lit.kind,
            lang_syntax::syntax::LiteralKind::Int | lang_syntax::syntax::LiteralKind::Char
        ) {
            return None;
        }
        let Ok(super::value::Value::Int(n)) = super::value::literal(lit) else {
            return None;
        };
        let v = i128::try_from(&n).ok()?;
        (v >= 0).then_some(v)
    }

    fn step_assign_in_dbm(&self, env: &Env, dbm: &mut Dbm, op: &str, left: ExprId, right: ExprId) {
        if op == "="
            && let Some((base, index)) = self.is_map_indexed_write(env, left)
        {
            if let Some(map_place) = self.resolve_place(env, base) {
                let container = Atom::Val(map_place.clone());
                let key_atom = self.key_expr_to_atom(env, dbm, index);
                let already_in = key_atom
                    .as_ref()
                    .is_some_and(|k| dbm.entails_contains(&container, k));
                let already_out = key_atom
                    .as_ref()
                    .is_some_and(|k| dbm.entails_not_contains(&container, k));
                let seed_key = !self.container_key_contains_f64(env, base);
                // Forget sub-places `m.*` (value at old key may change).
                dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => {
                        p.root == map_place.root
                            && p.path.len() > map_place.path.len()
                            && p.path.starts_with(&map_place.path)
                    }
                    _ => false,
                });
                let len_atom = Atom::Len(map_place);
                if !already_in {
                    dbm.assign_via_temp(len_atom.clone(), |d, t| {
                        d.add_le(Atom::Zero, t.clone(), -1);
                        if already_out {
                            d.add_eq(t.clone(), len_atom, 1);
                        } else {
                            d.add_le(len_atom.clone(), t.clone(), 0);
                            d.add_le(t.clone(), len_atom, 1);
                        }
                    });
                }
                dbm.invalidate_container_insert(&container, key_atom.as_ref(), seed_key);
            } else {
                dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => self.live.contains(&p.root),
                    _ => false,
                });
            }
            return;
        }
        let is_elem = self.is_indexed_subplace(env, left);
        if let Some(place) = self.place(env, left) {
            let target = Atom::Val(place.clone());
            match op {
                "=" => {
                    dbm.assign_via_temp(target, |d, t| {
                        self.constrain_expr(env, d, t, right);
                    });
                    // Invalidate sub-places `place.*` and `Len(place.*)` (preserving parent `xs` if `place` is `xs.0`!).
                    dbm.forget_matching(|a| match a {
                        Atom::Val(p) => p.extends(&place) && p != &place,
                        Atom::Len(p) => p.extends(&place),
                        _ => false,
                    });
                }
                "+=" | "-=" => {
                    let sign_add = op == "+=";
                    let r_atom = self
                        .resolve_place(env, right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(env, dbm, right));
                    dbm.assign_via_temp(target.clone(), |d, t| {
                        if let Some(c) = d.exact(&r_atom) {
                            let delta = if sign_add { c } else { c.saturating_neg() };
                            d.add_eq(t.clone(), target.clone(), delta);
                        } else if sign_add {
                            if let Some(lb) = d.lb(&r_atom)
                                && let Some(neg) = lb.checked_neg()
                            {
                                d.add_le(target.clone(), t.clone(), neg);
                            }
                            if let Some(ub) = d.ub(&r_atom) {
                                d.add_le(t.clone(), target.clone(), ub);
                            }
                            for (rhs_atom, k) in d.sum_upper_bounds(&target, &r_atom) {
                                d.add_le(t.clone(), rhs_atom, k);
                            }
                        } else {
                            if let Some(lb) = d.lb(&r_atom)
                                && let Some(neg) = lb.checked_neg()
                            {
                                d.add_le(t.clone(), target.clone(), neg);
                            }
                            if let Some(ub) = d.ub(&r_atom) {
                                d.add_le(target.clone(), t.clone(), ub);
                            }
                        }
                    });
                }
                _ => {
                    dbm.forget(&target);
                }
            }
        } else if is_elem {
            // Dynamic indexed write `xs[i] = v`: preserves `Len(xs)`, forgets any sub-places `xs.*`.
            if let Some(root) = self.indexed_root_place(env, left) {
                dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => {
                        p.root == root.root
                            && p.path.len() > root.path.len()
                            && p.path.starts_with(&root.path)
                    }
                    _ => false,
                });
            }
        } else {
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => self.live.contains(&p.root),
                _ => false,
            });
        }
    }

    // -------------------------------------------------------------------------
    // Write, Call & Live Invalidation + Branch Merge
    // -------------------------------------------------------------------------

    pub(super) fn invalidate_loop_mutations(&self, env: &mut Env, body: ExprId) {
        env.refinements.dbm = self.loop_fallback_dbm(env, &env.refinements.dbm, body);
    }

    pub(super) fn collect_condition_mutations(
        &self,
        env: &Env,
        condition: &Condition,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(e)
                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                    self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
                }
            }
        }
    }

    fn collect_call_mutations(
        &self,
        env: &Env,
        callee: ExprId,
        args: impl Iterator<Item = (Mode, ExprId)>,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let ast = self.ast(env.file);
        let args: Vec<(Mode, ExprId)> = args.collect();
        let length_preserving = match &ast.expr(callee).value {
            Expr::Path(path) => self
                .resolve(path.span)
                .is_some_and(|id| self.is_length_preserving_callee(id)),
            _ => false,
        };
        if !length_preserving {
            for &(mode, value) in &args {
                if matches!(mode, Mode::Mut | Mode::Shared) {
                    if let Some(id) = self.resolve_local(env, value) {
                        resized_colls.insert(id);
                        if self.shared_live.contains(&id) {
                            *has_open = true;
                        }
                    }
                    if mode == Mode::Shared {
                        *has_open = true;
                    }
                }
            }
        }
        let is_known_safe = match &ast.expr(callee).value {
            Expr::Path(path) => self.resolve(path.span).is_some_and(|id| {
                self.hir.operation_effect(id).is_none()
                    && (matches!(
                        self.hir.definition(id).kind,
                        lang_hir::DefinitionKind::Variant(_) | lang_hir::DefinitionKind::Type
                    ) || self
                        .hir
                        .intrinsic(id)
                        .is_some_and(|intr| !matches!(intr, lang_hir::Intrinsic::Derive))
                        || self.callables.get(&id).is_some_and(|sig| {
                            !sig.open_effects
                                && !sig.direct_open_effects
                                && !sig.has_open_effect_or_state_param()
                                && sig.effect_vars.is_empty()
                                && !sig.open_state
                                && sig.effects.iter().all(|e| e == "io")
                                && sig.state.is_empty()
                        }))
            }),
            _ => false,
        };
        if !is_known_safe && !length_preserving {
            *has_open = true;
        }
        self.collect_loop_mutations(env, callee, mutated_vars, resized_colls, has_open);
        for &(_, value) in &args {
            self.collect_loop_mutations(env, value, mutated_vars, resized_colls, has_open);
        }
    }

    pub(super) fn collect_loop_mutations(
        &self,
        env: &Env,
        expr: ExprId,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let ast = self.ast(env.file);
        match &ast.expr(expr).value {
            Expr::Binary { op, left, right } => {
                if matches!(
                    op.value.as_str(),
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
                ) {
                    if op.value == "="
                        && let Some((base, _)) = self.is_map_indexed_write(env, *left)
                    {
                        if let Some(p) = self.resolve_place(env, base) {
                            mutated_vars.insert(p.root);
                            resized_colls.insert(p.root);
                        } else {
                            *has_open = true;
                        }
                    } else if let Some(p) = self.place(env, *left) {
                        mutated_vars.insert(p.root);
                        if !self.is_indexed_subplace(env, *left) {
                            resized_colls.insert(p.root);
                        }
                    } else if !self.is_indexed_subplace(env, *left) {
                        *has_open = true;
                    }
                }
                self.collect_loop_mutations(env, *left, mutated_vars, resized_colls, has_open);
                self.collect_loop_mutations(env, *right, mutated_vars, resized_colls, has_open);
            }
            Expr::Call { callee, args } => {
                self.collect_call_mutations(
                    env,
                    *callee,
                    args.iter().map(|a| (a.mode, a.value)),
                    mutated_vars,
                    resized_colls,
                    has_open,
                );
            }
            Expr::Pipeline {
                value,
                mode,
                target,
                ..
            } => match &ast.expr(*target).value {
                Expr::Call { callee, args } => {
                    let extra = std::iter::once((*mode, *value))
                        .chain(args.iter().map(|a| (a.mode, a.value)));
                    self.collect_call_mutations(
                        env,
                        *callee,
                        extra,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
                _ => {
                    self.collect_call_mutations(
                        env,
                        *target,
                        std::iter::once((*mode, *value)),
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            },
            Expr::Block { statements, .. } => {
                for &stmt in statements {
                    let is_with_expr =
                        matches!(ast.stmt(stmt).value.kind, StmtKind::WithExpr { .. });
                    self.collect_stmt_mutations(env, stmt, mutated_vars, resized_colls, has_open);
                    if is_with_expr {
                        break;
                    }
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.collect_condition_mutations(
                    env,
                    condition,
                    mutated_vars,
                    resized_colls,
                    has_open,
                );
                self.collect_loop_mutations(env, *yes, mutated_vars, resized_colls, has_open);
                if let Some(no) = no {
                    self.collect_loop_mutations(env, *no, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::RecurLoop {
                inits,
                spec,
                body,
                exit,
            } => {
                for init in inits {
                    self.collect_loop_mutations(
                        env,
                        init.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
                for &h in &spec.helpers {
                    self.collect_stmt_mutations(env, h, mutated_vars, resized_colls, has_open);
                }
                self.collect_loop_mutations(env, *body, mutated_vars, resized_colls, has_open);
                if let Some(exit) = exit {
                    self.collect_loop_mutations(env, *exit, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    self.collect_loop_mutations(
                        env,
                        arg.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            }
            Expr::Match { value, arms, .. } => {
                self.collect_loop_mutations(env, *value, mutated_vars, resized_colls, has_open);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.collect_condition_mutations(
                            env,
                            g,
                            mutated_vars,
                            resized_colls,
                            has_open,
                        );
                    }
                    self.collect_loop_mutations(
                        env,
                        arm.body,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(b) => {
                            self.collect_loop_mutations(
                                env,
                                *b,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.collect_condition_mutations(
                                env,
                                condition,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                            self.collect_loop_mutations(
                                env,
                                *body,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                    }
                }
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Member { base: value, .. }
            | Expr::Transfer {
                value: Some(value), ..
            } => {
                self.collect_loop_mutations(env, *value, mutated_vars, resized_colls, has_open);
            }
            Expr::Index { base, index, .. } => {
                self.collect_loop_mutations(env, *base, mutated_vars, resized_colls, has_open);
                self.collect_loop_mutations(env, *index, mutated_vars, resized_colls, has_open);
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.collect_loop_mutations(env, *s, mutated_vars, resized_colls, has_open);
                }
                if let Some(e) = end {
                    self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::In { value, target, .. } => {
                self.collect_loop_mutations(env, *value, mutated_vars, resized_colls, has_open);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.collect_loop_mutations(
                                env,
                                *s,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                        if let Some(e) = end {
                            self.collect_loop_mutations(
                                env,
                                *e,
                                mutated_vars,
                                resized_colls,
                                has_open,
                            );
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(t) => {
                        self.collect_loop_mutations(env, *t, mutated_vars, resized_colls, has_open);
                    }
                }
            }
            Expr::With {
                handlers,
                statements,
                ..
            } => {
                for h in handlers {
                    self.collect_loop_mutations(
                        env,
                        h.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
                for &stmt in statements {
                    self.collect_stmt_mutations(env, stmt, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &item in items {
                    self.collect_loop_mutations(env, item, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    self.collect_loop_mutations(
                        env,
                        arg.value,
                        mutated_vars,
                        resized_colls,
                        has_open,
                    );
                }
            }
            Expr::Record { fields, .. } => {
                for f in fields {
                    if let Some(v) = f.value {
                        self.collect_loop_mutations(env, v, mutated_vars, resized_colls, has_open);
                    }
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.collect_loop_mutations(env, k, mutated_vars, resized_colls, has_open);
                    self.collect_loop_mutations(env, v, mutated_vars, resized_colls, has_open);
                }
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let lang_syntax::syntax::StringPart::Interpolation(e) = part {
                        self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_stmt_mutations(
        &self,
        env: &Env,
        stmt: StmtId,
        mutated_vars: &mut HashSet<DefinitionId>,
        resized_colls: &mut HashSet<DefinitionId>,
        has_open: &mut bool,
    ) {
        let ast = self.ast(env.file);
        match &ast.stmt(stmt).value.kind {
            StmtKind::Expr(e) | StmtKind::Defer(e) => {
                self.collect_loop_mutations(env, *e, mutated_vars, resized_colls, has_open);
            }
            StmtKind::Binding {
                value, fallback, ..
            } => {
                if let Some(v) = value {
                    self.collect_loop_mutations(env, *v, mutated_vars, resized_colls, has_open);
                }
                if let Some(f) = fallback {
                    self.collect_loop_mutations(env, *f, mutated_vars, resized_colls, has_open);
                }
            }
            StmtKind::With(h) => {
                self.collect_loop_mutations(env, h.value, mutated_vars, resized_colls, has_open);
            }
            StmtKind::WithExpr { desugared, .. } => {
                self.collect_loop_mutations(env, *desugared, mutated_vars, resized_colls, has_open);
            }
            _ => {}
        }
    }

    pub(super) fn note_array_push(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        // Exact monotonic +1 length update: preserves all `< len` / `<= len` bounds and advances `len(xs)` by +1!
        self.writes_place_preserving_len(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            let len_atom = Atom::Len(coll);
            env.refinements
                .dbm
                .assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_eq(t.clone(), len_atom, 1);
                });
        }
    }

    pub(super) fn note_array_pop(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        self.writes_place_preserving_len(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            let len_atom = Atom::Len(coll);
            let ge1 = env.refinements.dbm.lb(&len_atom).is_some_and(|l| l >= 1);
            env.refinements
                .dbm
                .assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_le(Atom::Zero, t.clone(), 0);
                    if ge1 {
                        d.add_eq(t.clone(), len_atom, -1);
                    } else {
                        d.add_le(t.clone(), len_atom, 0);
                    }
                });
        }
    }

    pub(super) fn note_array_clear(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        self.writes_place(env, expr, cause_span);
        if let Some(coll) = self.resolve_place(env, expr) {
            self.invalidate_shared_aliases(env, &coll, false);
            env.refinements.dbm.add_eq(Atom::Len(coll), Atom::Zero, 0);
        }
    }

    pub(super) fn note_map_insert(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        key_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let container = Atom::Val(coll.clone());
            let key_atom = key_expr.and_then(|k| self.key_expr_to_atom(env, &mut dbm, k));
            let already_in = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_contains(&container, k));
            let already_out = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_not_contains(&container, k));
            let seed_key = !self.container_key_contains_f64(env, coll_expr);
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll);
            if !already_in {
                dbm.assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_le(Atom::Zero, t.clone(), -1);
                    if already_out {
                        d.add_eq(t.clone(), len_atom, 1);
                    } else {
                        d.add_le(len_atom.clone(), t.clone(), 0);
                        d.add_le(t.clone(), len_atom, 1);
                    }
                });
            }
            dbm.invalidate_container_insert(&container, key_atom.as_ref(), seed_key);
            env.refinements.dbm = dbm;
            if let Some(coll) = self.resolve_place(env, coll_expr) {
                self.invalidate_shared_aliases(env, &coll, false);
            }
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(super) fn note_map_remove(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        key_expr: Option<ExprId>,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let container = Atom::Val(coll.clone());
            let key_atom = key_expr.and_then(|k| self.key_expr_to_atom(env, &mut dbm, k));
            let already_in = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_contains(&container, k));
            let already_out = key_atom
                .as_ref()
                .is_some_and(|k| dbm.entails_not_contains(&container, k));
            let seed_absent = !self.container_key_contains_f64(env, coll_expr);
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll);
            if !already_out {
                dbm.assign_via_temp(len_atom.clone(), |d, t| {
                    d.add_le(Atom::Zero, t.clone(), 0);
                    if already_in {
                        d.add_eq(t.clone(), len_atom, -1);
                    } else {
                        d.add_le(t.clone(), len_atom.clone(), 0);
                        d.add_le(len_atom, t.clone(), 1);
                    }
                });
            }
            dbm.invalidate_container_remove(&container, key_atom.as_ref(), seed_absent);
            env.refinements.dbm = dbm;
            if let Some(coll) = self.resolve_place(env, coll_expr) {
                self.invalidate_shared_aliases(env, &coll, false);
            }
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(super) fn note_map_pop_entry(
        &mut self,
        env: &mut Env,
        coll_expr: ExprId,
        cause_span: Span,
    ) {
        self.invalidate_option_writes(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            let mut dbm = std::mem::take(&mut env.refinements.dbm);
            let container = Atom::Val(coll.clone());
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => {
                    p.root == coll.root
                        && p.path.len() > coll.path.len()
                        && p.path.starts_with(&coll.path)
                }
                _ => false,
            });
            let len_atom = Atom::Len(coll);
            let ge1 = dbm.lb(&len_atom).is_some_and(|l| l >= 1);
            dbm.assign_via_temp(len_atom.clone(), |d, t| {
                d.add_le(Atom::Zero, t.clone(), 0);
                if ge1 {
                    d.add_eq(t.clone(), len_atom, -1);
                } else {
                    d.add_le(t.clone(), len_atom, 0);
                }
            });
            dbm.invalidate_container_remove(&container, None, false);
            env.refinements.dbm = dbm;
            if let Some(coll) = self.resolve_place(env, coll_expr) {
                self.invalidate_shared_aliases(env, &coll, false);
            }
        } else {
            self.writes_place(env, coll_expr, cause_span);
        }
    }

    pub(super) fn note_map_clear(&mut self, env: &mut Env, coll_expr: ExprId, cause_span: Span) {
        self.writes_place(env, coll_expr, cause_span);
        if let Some(coll) = self.resolve_place(env, coll_expr) {
            env.refinements
                .dbm
                .invalidate_container_clear(&Atom::Val(coll.clone()));
            env.refinements.dbm.add_eq(Atom::Len(coll), Atom::Zero, 0);
        }
    }

    pub(super) fn is_length_preserving_callee(&self, id: DefinitionId) -> bool {
        if matches!(self.hir.intrinsic(id), Some(Intrinsic::ArraySwap)) {
            return true;
        }
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Array")
            && matches!(def.name.value.as_str(), "sort" | "sort_by" | "reverse")
    }

    pub(super) fn is_array_clear_callee(&self, id: DefinitionId) -> bool {
        let def = self.hir.definition(id);
        self.hir.is_stdlib_file(def.name.span.file)
            && self.hir.primitive_module(id) == Some("Array")
            && def.name.value == "clear"
    }

    pub(super) fn assign_place(
        &mut self,
        env: &mut Env,
        op: &str,
        left: ExprId,
        right: ExprId,
        cause_span: Span,
    ) {
        // 1. Invalidate option narrowings as before.
        self.invalidate_option_writes(env, left, cause_span);
        // 2. Atomic DBM update via `assign_via_temp` (preserving parent `Len` on indexed writes!).
        let mut dbm = std::mem::take(&mut env.refinements.dbm);
        self.step_assign_in_dbm(env, &mut dbm, op, left, right);
        env.refinements.dbm = dbm;
        // 3. Re-seed composite lengths, call return proofs & type invariants on `=` assignments!
        if op == "="
            && let Some(place) = self.place(env, left)
        {
            self.seed_place_from_expr(env, &place, right);
            if let Some(rhs_ty) = self
                .types
                .get(&self.ast(env.file).expr(right).span)
                .cloned()
            {
                self.seed_type_invariants(env, &place, &rhs_ty);
            }
        }
    }

    pub(super) fn writes_place(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        self.writes_place_inner(env, expr, cause_span, false);
    }

    pub(super) fn writes_place_preserving_len(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        cause_span: Span,
    ) {
        self.writes_place_inner(env, expr, cause_span, true);
    }

    fn is_indexed_subplace(&self, env: &Env, mut expr: ExprId) -> bool {
        let ast = self.ast(env.file);
        loop {
            match &ast.expr(expr).value {
                Expr::Index { .. } => return true,
                Expr::Member { base, .. } => expr = *base,
                _ => return false,
            }
        }
    }

    fn indexed_root_place(&self, env: &Env, mut expr: ExprId) -> Option<Place> {
        let ast = self.ast(env.file);
        loop {
            match &ast.expr(expr).value {
                Expr::Index { base, .. } => {
                    if let Some(p) = self.place(env, *base) {
                        return Some(p);
                    }
                    expr = *base;
                }
                Expr::Member { base, .. } => expr = *base,
                _ => return self.place(env, expr),
            }
        }
    }

    fn invalidate_place_proofs(&self, env: &mut Env, target: &Place) {
        env.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) | Atom::Len(p) => p.extends(target),
            _ => false,
        });
    }

    fn invalidate_option_writes(&mut self, env: &mut Env, expr: ExprId, cause_span: Span) {
        let is_element_write = self.is_indexed_subplace(env, expr);
        if let Some(place) = self.place(env, expr) {
            let mut dropped = Vec::new();
            for (candidate, fact) in &mut env.refinements.options {
                if candidate.root == place.root
                    && candidate.path.iter().zip(&place.path).all(|(a, b)| a == b)
                {
                    if fact.invalidated.is_none() && fact.depth > 0 {
                        dropped.push(self.format_place(candidate));
                    }
                    fact.invalidated = Some((Code::E0310, cause_span));
                }
            }
            for path in dropped {
                self.narrow_drops.push(NarrowDrop {
                    span: cause_span,
                    path,
                    cause: NarrowDropCause::OverlappingWrite,
                });
            }
        } else if !is_element_write {
            self.invalidate_live(
                env,
                Code::E0310,
                cause_span,
                NarrowDropCause::OverlappingWrite,
            );
        }
    }

    fn writes_place_inner(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        cause_span: Span,
        preserve_len: bool,
    ) {
        self.invalidate_option_writes(env, expr, cause_span);
        let is_element_write = self.is_indexed_subplace(env, expr);
        if let Some(place) = self.resolve_place(env, expr) {
            // Soundness fix: ALWAYS invalidate `Len(place.*)` when `!preserve_len`, even when
            // `place` is an indexed sub-collection `xs.0` (since `p.extends(&place)` preserves
            // parent `xs`'s length while wiping `xs.0` and `xs.0.*`!).
            env.refinements.dbm.forget_matching(|a| match a {
                Atom::Val(p) => p.extends(&place),
                Atom::Len(p) => !preserve_len && p.extends(&place),
                _ => false,
            });
            self.invalidate_shared_aliases(env, &place, preserve_len);
        } else if is_element_write {
            if let Some(root) = self.indexed_root_place(env, expr) {
                env.refinements.dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => {
                        p.root == root.root
                            && p.path.len() > root.path.len()
                            && p.path.starts_with(&root.path)
                    }
                    _ => false,
                });
            }
        } else {
            self.invalidate_live_proofs(env);
        }
    }

    fn invalidate_shared_aliases(&self, env: &mut Env, target: &Place, preserve_len: bool) {
        if !self.shared_live.contains(&target.root) {
            return;
        }
        env.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) => {
                p.root != target.root
                    && self.live.contains(&p.root)
                    && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
            }
            Atom::Len(p) => {
                !preserve_len
                    && p.root != target.root
                    && self.live.contains(&p.root)
                    && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
            }
            _ => false,
        });
    }

    pub(super) fn invalidate_live_proofs(&self, env: &mut Env) {
        env.refinements.dbm.forget_matching(|a| match a {
            Atom::Val(p) | Atom::Len(p) => {
                self.live.contains(&p.root)
                    && !(p.path.is_empty() && self.confined_locals.contains(&p.root))
            }
            _ => false,
        });
    }

    pub(super) fn invalidate_live(
        &mut self,
        env: &mut Env,
        code: Code,
        cause_span: Span,
        cause: NarrowDropCause,
    ) {
        let mut dropped = Vec::new();
        for (place, fact) in &mut env.refinements.options {
            if self.live.contains(&place.root) && fact.invalidated.is_none() {
                if fact.depth > 0 {
                    dropped.push(self.format_place(place));
                }
                fact.invalidated = Some((code, cause_span));
            }
        }
        for path in dropped {
            self.narrow_drops.push(NarrowDrop {
                span: cause_span,
                path,
                cause,
            });
        }
        self.invalidate_live_proofs(env);
    }

    fn format_place(&self, place: &Place) -> String {
        let mut out = self.hir.definition(place.root).name.value.clone();
        for seg in &place.path {
            out.push('.');
            out.push_str(seg);
        }
        out
    }

    pub(super) fn merge_refinements(&self, a: &Env, b: &Env, a_ty: &Ty, b_ty: &Ty) -> Refinements {
        if a_ty == &Ty::Never {
            return b.refinements.clone();
        }
        if b_ty == &Ty::Never {
            return a.refinements.clone();
        }
        self.merge_refinement_states(&a.refinements, &b.refinements)
    }

    pub(super) fn merge_refinement_states(&self, a: &Refinements, b: &Refinements) -> Refinements {
        let mut options = HashMap::new();
        for (place, first) in &a.options {
            if let Some(second) = b.options.get(place) {
                let depth = first.depth.min(second.depth);
                let is_none = first.is_none && second.is_none;
                let invalidated = first.invalidated.or(second.invalidated);
                options.insert(
                    place.clone(),
                    Fact {
                        depth,
                        is_none,
                        invalidated,
                    },
                );
            }
        }
        let dbm = Dbm::join(&a.dbm, &b.dbm);
        Refinements {
            options,
            dbm,
            call_proofs: HashMap::new(),
        }
    }
}
