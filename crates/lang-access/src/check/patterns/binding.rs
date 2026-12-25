use lang_syntax::syntax::Name;

use super::super::*;
use super::BindArgs;

impl Analyzer<'_> {
    pub(super) fn bind_binding(
        &mut self,
        args: &BindArgs<'_>,
        ledger: &mut Ledger,
        own: &Storage,
        name: &Name,
        mut value: Datum,
    ) {
        let BindArgs {
            ctx,
            storage,
            site,
            span: _,
        } = *args;
        let binding = self
            .definition(name.span)
            .unwrap_or_else(|| lang_source::ice!("unresolved binding pattern"));
        let declaration = self.program.hir.definition(binding).name.span;
        if ctx.in_function {
            self.binding_scopes.insert(declaration, ctx.scope);
        }
        let mode = if own.mode == Mode::Plain {
            storage.mode
        } else {
            own.mode
        };
        let variable = own.variable || storage.variable;
        let access = Access::from_mode(mode);
        let binding_ty = self.program.bindings.get(&binding);
        let binding_is_ctl = binding_ty.is_some_and(|ty| self.program.is_ctl_ty(ty));
        let binding_is_linear_root = binding_ty.is_some_and(|ty| self.program.is_linear_root(ty));
        let binding_is_user_linear = binding_is_linear_root && !binding_is_ctl;
        let binding_is_must_consume = binding_ty.is_some_and(|ty| self.program.is_must_consume(ty));
        let binding_is_collection =
            binding_ty.is_some_and(|ty| matches!(ty, Ty::Array(_) | Ty::Map(..)));
        let is_scoped_linear_borrow = site == BindingSite::ScopedPattern
            && binding_is_user_linear
            && matches!(mode, Mode::Ref | Mode::Mut)
            && value
                .roots
                .iter()
                .any(|r| r.mode == Access::Ref || r.call_scoped_access);
        if variable {
            self.requirement(
                ctx,
                name.span,
                Obligation::Replace(declaration),
                "var requires reachable slot replacement",
            );
        }
        if matches!(mode, Mode::Mut | Mode::Shared) {
            if !binding_is_user_linear {
                self.require_schema(ctx, &value, SchemaRequirement::Writable);
            }
            self.requirement(
                ctx,
                name.span,
                Obligation::Write(declaration),
                "writable binding requires reachable use",
            );
        }
        match mode {
            Mode::Mut if site == BindingSite::Declaration => {
                if !binding_is_user_linear {
                    self.check_exclusive_reception(&value, name.span);
                }
            }
            Mode::Mut if !value.requires_new && !value.writers() => {
                if !binding_is_user_linear {
                    self.error(
                        Code::E0520,
                        name.span,
                        "binding cannot manufacture write authority",
                    );
                }
            }
            Mode::Shared => self.require_shared_local(ctx, declaration, &value),
            Mode::Ref => {
                if !is_scoped_linear_borrow {
                    self.check_ref_binding(name.span, &value, variable);
                    if variable {
                        self.check_ref_scope(name.span, &value, ctx.scope);
                    }
                }
            }
            Mode::Via if ctx.via.is_empty() && !ctx.member_via => {
                self.error(Code::E0412, name.span, "let via requires a mode template");
            }
            Mode::Via
                if !value.origins().any(|origin| {
                    origin.inherits_mode
                        || origin
                            .callback_result
                            .is_some_and(|result| result.cap.is_none())
                        || !origin.reception.is_empty()
                }) =>
            {
                self.error(
                    Code::E0550,
                    name.span,
                    "let via requires mode-dependent provenance",
                );
            }
            _ => {}
        }
        if let Some(ty) = binding_ty {
            if self.program.is_value(ty)
                && !binding_is_user_linear
                && matches!(mode, Mode::Mut | Mode::Shared | Mode::Ref)
            {
                self.error(
                    Code::E0402,
                    name.span,
                    "value-type binding cannot carry live access",
                );
            } else if self.program.is_let_type(ty)
                && matches!(mode, Mode::Mut | Mode::Shared | Mode::Ref)
            {
                self.error(
                    Code::E0402,
                    name.span,
                    "let type binding cannot carry ref, mut, or ^mut access",
                );
            } else if self.program.is_let_type(ty) && mode == Mode::Via {
                self.error(
                    Code::E0550,
                    name.span,
                    "via is invalid on a let type binding",
                );
            } else if binding_is_ctl && variable {
                self.error(
                    Code::E0532,
                    name.span,
                    "ctl continuation cannot be stored in a reassignable slot",
                );
            } else if binding_is_ctl && mode != Mode::Plain {
                self.error(
                    Code::E0402,
                    name.span,
                    "ctl continuation is linear and cannot carry an access mode",
                );
            } else if binding_is_must_consume && !ctx.in_function {
                self.error(
                    Code::E0625,
                    name.span,
                    "must-consume value cannot be stored in a top-level binding",
                );
            } else if binding_is_must_consume && variable {
                self.error(
                    Code::E0532,
                    name.span,
                    "must-consume value cannot be stored in a reassignable slot",
                );
            } else if binding_is_must_consume && mode == Mode::Shared {
                self.error(
                    Code::E0510,
                    name.span,
                    "must-consume value cannot be shared",
                );
            } else if binding_is_user_linear && mode == Mode::Ref && !is_scoped_linear_borrow {
                self.error(
                            Code::E0402,
                            name.span,
                            "linear type cannot be bound with let ref; pass ref to a function parameter instead",
                        );
            } else if binding_is_user_linear && mode == Mode::Via {
                self.error(Code::E0550, name.span, "linear value cannot use via");
            }
        }
        if binding_is_must_consume && mode != Mode::Ref && !is_scoped_linear_borrow {
            let had_linear = !value.all_linear().is_empty();
            let has_bound_dep = value.roots.iter().any(|r| !r.dependencies.is_empty());
            if had_linear || has_bound_dep {
                self.consume_linear(ctx, ledger, &mut value);
                if had_linear || !binding_is_collection {
                    ledger.record_linear(&mut value, name.span, binding_is_collection);
                }
            }
        }
        if mode == Mode::Plain {
            if !binding_is_must_consume {
                let preserves_token = value.token_region.is_some()
                    || value.origins().any(|o| o.region_token_scope.is_some());
                if binding_ty.is_some_and(|ty| self.program.is_value(ty)) {
                    if !preserves_token {
                        value = Datum::default();
                    }
                } else {
                    self.freeze_value(ctx, ledger, &mut value, name.span);
                }
            }
        } else if mode != Mode::Via {
            value.receive_binding(access);
            if is_scoped_linear_borrow {
                for root in &mut value.roots {
                    root.call_scoped_access = true;
                }
            }
        } else {
            value.forget_collection_layout();
        }
        if binding_is_must_consume && value.roots.is_empty() {
            let mut source = Datum::source(name.span, access, true);
            source.linear = value.into_inner().linear;
            value = source;
        }
        value.transform(&mut |origin| {
            origin.dependencies.insert(declaration.into());
        });
        ledger.stamp(&mut value);
        ledger.slots.insert(
            declaration,
            Slot {
                decl: declaration,
                variable,
                mode,
                value,
            },
        );
    }
}
