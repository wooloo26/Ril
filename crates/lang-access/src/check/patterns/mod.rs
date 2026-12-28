mod binding;
mod composite;

use super::*;

pub(super) struct BindArgs<'a> {
    pub(super) ctx: &'a Context,
    pub(super) storage: &'a Storage,
    pub(super) site: BindingSite,
    pub(super) span: Span,
}

impl Analyzer<'_> {
    pub(in crate::check) fn bind(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        id: PatternId,
        storage: &Storage,
        mut value: Datum,
        site: BindingSite,
    ) {
        let node = self.ast(ctx.file).pattern(id);
        let args = BindArgs {
            ctx,
            storage,
            site,
            span: node.span,
        };
        match &node.value {
            Pattern::Binding(own, name) => self.bind_binding(&args, ledger, own, name, value),
            Pattern::Wildcard | Pattern::Rest(None) => {
                self.discard(ledger, &value);
            }
            Pattern::Tuple(items) => self.bind_tuple(&args, ledger, items, value),
            Pattern::Slice { text, elements } => {
                self.bind_slice(&args, ledger, *text, elements, value);
            }
            Pattern::Wrap(_, items) => self.bind_wrap(&args, ledger, items, value),
            Pattern::Constructor(path, payload) => {
                let variant_name = path.segments.last().map(|s| s.name.value.as_str());
                self.bind_constructor(&args, ledger, variant_name, payload.as_deref(), value);
            }
            Pattern::DynamicConstructor { payload, .. } => {
                self.bind_dynamic_constructor(&args, ledger, *payload, value);
            }
            Pattern::Record { fields, rest } => {
                self.bind_record(&args, ledger, fields, rest, value);
            }
            Pattern::Or(items) => {
                let mut alternatives = Vec::new();
                for (index, &item) in items.iter().enumerate() {
                    let mut branch = ledger.clone();
                    branch.take_choice(node.span, index);
                    let mut value = value.clone();
                    branch.stamp(&mut value);
                    self.bind(ctx, &mut branch, item, storage, value, site);
                    alternatives.push(branch);
                }
                ledger.merge_bindings(&alternatives);
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                let binding_span = self.ast(ctx.file).pattern(*binding).span;
                let subset_ty = self.ty(binding_span);
                if storage.mode == Mode::Plain
                    && self.program.is_must_consume(subset_ty)
                    && value.all_linear().is_empty()
                {
                    ledger.record_linear(
                        &mut value,
                        node.span,
                        matches!(subset_ty, Ty::Array(_) | Ty::Map(..)),
                    );
                }
                self.bind(ctx, ledger, *binding, storage, value, site);
            }
            Pattern::RangeBind { lo, hi, .. } => {
                for name in [lo, hi] {
                    let binding = self
                        .definition(name.span)
                        .unwrap_or_else(|| lang_source::ice!("unresolved range bind pattern"));
                    let declaration = self.program.hir.definition(binding).name.span;
                    if ctx.in_function {
                        self.binding_scopes.insert(declaration, ctx.scope);
                    }
                    ledger.slots.insert(
                        declaration,
                        Slot {
                            decl: declaration,
                            variable: false,
                            mode: Mode::Plain,
                            value: Datum::default(),
                        },
                    );
                }
            }
            Pattern::Range { start, end, .. } => {
                let consumed_before = ledger.linear_consumed.len();
                let mut bound_ctx = ctx.clone();
                for &bound in start.iter().chain(end) {
                    self.expr(&mut bound_ctx, ledger, bound);
                }
                if ledger.linear_consumed.len() > consumed_before {
                    self.error(
                        Code::E0548,
                        node.span,
                        "range pattern bound cannot consume a must-consume value",
                    );
                }
            }
            _ => {}
        }
    }

    pub(in crate::check) fn pattern_has_binding(ast: &Ast, id: PatternId) -> bool {
        match &ast.pattern(id).value {
            Pattern::Binding(..) | Pattern::Rest(Some(_)) | Pattern::RangeBind { .. } => true,
            Pattern::Wildcard
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Type(_)
            | Pattern::TypeBinding(_)
            | Pattern::Rest(None) => false,
            Pattern::Tuple(items)
            | Pattern::Wrap(_, items)
            | Pattern::Slice {
                elements: items, ..
            }
            | Pattern::Or(items) => items
                .iter()
                .any(|&item| Self::pattern_has_binding(ast, item)),
            Pattern::Constructor(_, payload) => payload
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .any(|&item| Self::pattern_has_binding(ast, item)),
            Pattern::DynamicConstructor { payload, .. } => {
                payload.is_some_and(|p| Self::pattern_has_binding(ast, p))
            }
            Pattern::Record { fields, rest } => {
                rest.binding().is_some()
                    || fields.iter().any(|field| {
                        field
                            .pattern
                            .is_none_or(|p| Self::pattern_has_binding(ast, p))
                    })
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => Self::pattern_has_binding(ast, *binding),
        }
    }

    pub(in crate::check) fn check_via_pattern(&mut self, ctx: &Context, id: PatternId, mode: Mode) {
        if mode != Mode::Via {
            return;
        }
        let ast = self.ast(ctx.file);
        if !Self::pattern_has_binding(ast, id) {
            let span = ast.pattern(id).span;
            if ctx.via.is_empty() && !ctx.member_via {
                self.error(Code::E0412, span, "via pattern requires a mode template");
            } else {
                self.error(
                    Code::E0550,
                    span,
                    "via is redundant on a pattern that introduces no bindings",
                );
            }
        }
    }

    pub(in crate::check) fn bind_on_match(
        &mut self,
        ctx: &Context,
        ledger: &mut Ledger,
        pattern: PatternId,
        storage: &Storage,
        value: &Datum,
        site: BindingSite,
    ) -> bool {
        let paths = self.pattern_paths(ctx, ledger, pattern, value, true);
        let alternatives = paths
            .into_iter()
            .map(|(mut path, selected)| {
                self.bind(ctx, &mut path, pattern, storage, selected, site);
                path
            })
            .collect();
        ledger.continue_at_pattern(alternatives)
    }
}
