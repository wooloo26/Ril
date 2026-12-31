//! Behavior promises in value types. The access pass can discharge a missing
//! promise for a concrete closure. A control-flow join must be safe before
//! choosing a branch, even if the first arm happens to be more precise.

use std::sync::Arc;

use lang_syntax::syntax::ForbiddenBehavior;

use crate::{Callable, GenericValue, Ty};

impl Ty {
    /// Visit corresponding callable signatures. A callable parameter reverses
    /// the direction of the contract, its result preserves it.
    fn zip_callables(
        &mut self,
        other: &Ty,
        input: bool,
        f: &mut impl FnMut(&mut Callable, &Callable, bool),
    ) {
        if *self == *other {
            return;
        }
        let other = other.base_ty();
        match (self, other) {
            (Ty::Refined(ty, _), rhs) => ty.zip_callables(rhs, input, f),
            (Ty::Callable(a), Ty::Callable(b)) => {
                let a = Arc::make_mut(a);
                f(a, b, input);
                for (ap, bp) in a.parameters.iter_mut().zip(&b.parameters) {
                    ap.ty.zip_callables(&bp.ty, !input, f);
                }
                a.result.zip_callables(&b.result, input, f);
            }
            (Ty::Tuple(a), Ty::Tuple(b)) => {
                for (am, bm) in a.iter_mut().zip(b) {
                    am.ty.zip_callables(&bm.ty, input, f);
                }
            }
            (Ty::Record(a, _), Ty::Record(b, _)) => {
                for (name, member) in a {
                    if let Some(bm) = b.get(name) {
                        member.ty.zip_callables(&bm.ty, input, f);
                    }
                }
            }
            (Ty::Array(a), Ty::Array(b)) => a.ty.zip_callables(&b.ty, input, f),
            (Ty::Map(k, a), Ty::Map(l, b)) => {
                k.zip_callables(l, input, f);
                a.ty.zip_callables(&b.ty, input, f);
            }
            (Ty::Set(a), Ty::Set(b)) => a.zip_callables(b, input, f),
            (Ty::Adt(a), Ty::Adt(b)) if a.definition == b.definition => {
                for (x, y) in Arc::make_mut(a).arguments.iter_mut().zip(&b.arguments) {
                    if let (GenericValue::Type(x), GenericValue::Type(y)) = (x, y) {
                        x.zip_callables(y, input, f);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn join_callable_promises(mut self, other: &Ty) -> Self {
        if !self.any_nested_callable(&Callable::has_any_forbid)
            && !other.any_nested_callable(&Callable::has_any_forbid)
        {
            return self;
        }
        self.zip_callables(other, false, &mut |a, b, input| {
            if input {
                // The caller must satisfy both possible callees.
                for behavior in b.effective_forbid_behaviors() {
                    if !a.forbids_behavior(behavior) {
                        a.forbid_behaviors.push(behavior);
                    }
                }
            } else {
                let gc = ForbiddenBehavior::Gc;
                let both_no_gc = a.forbids_behavior(gc) && b.forbids_behavior(gc);
                let mut common = a.effective_forbid_behaviors();
                common.retain(|&behavior| b.forbids_behavior(behavior));
                if both_no_gc
                    && !common.contains(&gc)
                    && !common.contains(&ForbiddenBehavior::Alloc)
                {
                    common.push(gc);
                }
                a.forbid_all_effects &= b.forbid_all_effects;
                a.forbid_behaviors = common;
            }
        });
        self
    }

    /// Guarantees missing below the current value (e.g. the callable inside
    /// Ctl or a method in a record). Direct invocations have a distinct proof
    /// from the values returned by that invocation.
    pub fn missing_nested_behaviors(&self, expected: &Ty) -> Vec<ForbiddenBehavior> {
        let mut actual = self.clone();
        let mut missing = Vec::new();
        let mut skip_root = matches!(self.base_ty(), Ty::Callable(_));
        actual.zip_callables(expected, false, &mut |a, b, input| {
            if std::mem::take(&mut skip_root) {
                return;
            }
            let (given, needed) = if input { (b, &*a) } else { (&*a, b) };
            for behavior in needed.effective_forbid_behaviors() {
                if behavior != ForbiddenBehavior::Ctl
                    && !given.forbids_behavior(behavior)
                    && !missing.contains(&behavior)
                {
                    missing.push(behavior);
                }
            }
        });
        missing
    }
}
