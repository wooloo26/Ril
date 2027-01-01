use lang_syntax::syntax::{ExprId, Mode};

use super::{
    Member, Ty,
    check::{Checker, Env},
};

#[derive(Clone, Debug)]
pub enum Step {
    Field(String),
    Position(usize),
    Elements,
}

#[derive(Clone)]
pub struct Adjustment {
    pub path: Vec<Step>,
    pub mode: Mode,
}

impl Checker<'_> {
    /// At a value boundary a known, visible enclosing sum may receive one
    /// of its subsets. Keep the expression's own type and provenance in
    /// the typed tree. The receiver sees the enclosing sum, with its outer
    /// refinement still to be proved. Storage and signature compatibility
    /// continue to use ordinary type equality and subtyping.
    pub(super) fn value_expr(
        &mut self,
        env: &mut Env,
        expression: ExprId,
        expected: Option<&Ty>,
    ) -> Ty {
        let actual = self.expr(env, expression, expected);
        if let Some(expected) = expected
            && matches!(actual.base_ty(), Ty::Adt(_) | Ty::Infer(_))
            && matches!(expected.base_ty(), Ty::Adt(_) | Ty::Infer(_))
        {
            let from = self.normalize(&actual);
            let to = self.normalize(expected);
            if let (Ty::Adt(source), Ty::Adt(target)) = (from.base_ty(), to.base_ty())
                && source.definition != target.definition
                && (self.sum_subset(env, from.base_ty(), to.base_ty())
                    || self.infer_sum_subset(env, from.base_ty(), target))
                && (!self.is_must_consume_ty(env, &from) || self.is_must_consume_ty(env, &to))
            {
                return to.base_ty().clone();
            }
        }
        actual
    }

    pub(super) fn receive(&mut self, env: &mut Env, expression: ExprId, expected: &Ty) -> Ty {
        let actual = self.value_expr(env, expression, Some(expected));
        if self.fits(env, &actual, expected) {
            return actual;
        }
        let span = self.ast(env.ctx.file).expr(expression).span;
        let mut adjustments = Vec::new();
        if self.adjustments(
            env,
            &self.normalize(&actual),
            &self.normalize(expected),
            &mut Vec::new(),
            &mut adjustments,
        ) && !adjustments.is_empty()
        {
            self.receptions.insert(span, adjustments);
        } else {
            self.require(env, span, &actual, expected);
        }
        actual
    }

    fn adjustments(
        &mut self,
        env: &Env,
        actual: &Ty,
        expected: &Ty,
        path: &mut Vec<Step>,
        adjustments: &mut Vec<Adjustment>,
    ) -> bool {
        match (actual, expected) {
            (Ty::Refined(a, _), Ty::Refined(b, _)) => {
                self.adjustments(env, a, b, path, adjustments)
            }
            (Ty::Refined(a, _), b) => self.adjustments(env, a, b, path, adjustments),
            (a, Ty::Refined(b, _)) => self.adjustments(env, a, b, path, adjustments),
            (Ty::Array(a), Ty::Array(b)) => {
                path.push(Step::Elements);
                let equivalent = self.member_adjustments(env, a, b, path, adjustments);
                path.pop();
                equivalent
            }
            (Ty::Map(ka, a), Ty::Map(kb, b))
                if self.fits(env, ka, kb) && self.fits(env, kb, ka) =>
            {
                path.push(Step::Elements);
                let equivalent = self.member_adjustments(env, a, b, path, adjustments);
                path.pop();
                equivalent
            }
            (Ty::Set(a), Ty::Set(b)) => self.fits(env, a, b) && self.fits(env, b, a),
            (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
                a.iter().zip(b).enumerate().all(|(index, (from, to))| {
                    path.push(Step::Position(index));
                    let equivalent = self.member_adjustments(env, from, to, path, adjustments);
                    path.pop();
                    equivalent
                })
            }
            (Ty::Record(a, false), Ty::Record(b, false)) if a.len() == b.len() => {
                a.iter().all(|(key, from)| {
                    let Some(to) = b.get(key) else { return false };
                    path.push(Step::Field(key.clone()));
                    let equivalent = self.member_adjustments(env, from, to, path, adjustments);
                    path.pop();
                    equivalent
                })
            }
            (Ty::Adt(a), Ty::Adt(b))
                if a.definition == b.definition
                    && a.arguments.len() == b.arguments.len()
                    && (actual.is_option(self.hir) || actual.is_result(self.hir)) =>
            {
                a.arguments
                    .iter()
                    .zip(&b.arguments)
                    .enumerate()
                    .all(|(idx, (fa, tb))| match (fa, tb) {
                        (crate::GenericValue::Type(ft), crate::GenericValue::Type(tt)) => {
                            path.push(Step::Position(idx));
                            let ok = self.adjustments(env, ft, tt, path, adjustments);
                            path.pop();
                            ok
                        }
                        _ => fa == tb,
                    })
            }
            _ => self.fits(env, actual, expected),
        }
    }

    fn member_adjustments(
        &mut self,
        env: &Env,
        actual: &Member,
        expected: &Member,
        path: &mut Vec<Step>,
        adjustments: &mut Vec<Adjustment>,
    ) -> bool {
        if actual.mode.variable != expected.mode.variable {
            return false;
        }
        if actual.mode.mode != expected.mode.mode && expected.mode.mode != Mode::Via {
            adjustments.push(Adjustment {
                path: path.clone(),
                mode: expected.mode.mode,
            });
        }
        self.adjustments(env, &actual.ty, &expected.ty, path, adjustments)
    }
}
