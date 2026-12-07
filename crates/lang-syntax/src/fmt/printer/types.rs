use lang_source::span::Span;

use crate::{
    fmt::doc::DocId,
    syntax::{FieldTail, Mode, Type, TypeField, TypeId},
};

use super::Printer;

impl<'src, 'a> Printer<'src, 'a> {
    pub(super) fn print_type(&mut self, id: TypeId) -> DocId {
        let spanned = self.ast.ty(id);
        let span = spanned.span;
        let ty = spanned.value.clone();
        let self_is_parens = matches!(
            ty,
            Type::Unit | Type::Tuple(_) | Type::TupleAny | Type::MappedTuple { .. }
        );
        let pdepth = self.tokens.paren_depth(span, self_is_parens);

        let doc = match ty {
            Type::PatternBinding(name) => {
                let l = self.arena.text("let ");
                let n = self.arena.owned(name.value);
                self.arena.concat(&[l, n])
            }
            Type::PatternWildcard => self.arena.text("_"),
            Type::PatternLiteral(lit) => self.print_literal(&lit),
            Type::Named(path) => self.print_path(&path),
            Type::Unit => self.arena.text("()"),
            Type::TupleAny => self.arena.text("(..)"),
            Type::Tuple(elems) => {
                let items: Vec<(Span, DocId)> = elems
                    .iter()
                    .map(|(st, tid)| {
                        let s = self.print_storage(st, true);
                        let t = self.print_type(*tid);
                        (self.ast.ty(*tid).span, self.arena.concat(&[s, t]))
                    })
                    .collect();
                self.print_delimited_list("(", ")", items, span.start, span.end, false)
            }
            Type::Array(storage, elem) => {
                let l = self.arena.text("[");
                let st = self.print_storage(&storage, false);
                let r = self.arena.text("]");
                let e = self.print_type(elem);
                self.arena.concat(&[l, st, r, e])
            }
            Type::Map(k, storage, v) => {
                let l = self.arena.text("[");
                let kd = self.print_type(k);
                let col = self.arena.text(": ");
                let st = self.print_storage(&storage, true);
                let vd = self.print_type(v);
                let r = self.arena.text("]");
                self.arena.concat(&[l, kd, col, st, vd, r])
            }
            Type::Result(ok, err) => {
                let items = vec![
                    (self.ast.ty(ok).span, self.print_type(ok)),
                    (self.ast.ty(err).span, self.print_type(err)),
                ];
                self.print_delimited_list("!<", ">", items, span.start, span.end, false)
            }
            Type::Option(inner) => {
                let q = self.arena.text("?");
                let t = self.print_type(inner);
                self.arena.concat(&[q, t])
            }
            Type::Record { fields, tail } => self.print_record_type(&fields, tail.as_ref(), span),
            Type::Mapped {
                storage,
                pattern,
                iterable,
                field,
            } => {
                let o = self.arena.text(".{ ");
                let st = self.print_storage(&storage, true);
                let lb = self.arena.text("[");
                let it = self.print_expr(iterable);
                let a = self.arena.text(" as ");
                let pat = self.print_pattern(pattern);
                let rb = self.arena.text("]: ");
                let f = self.print_type(field);
                let c = self.arena.text(" }");
                self.arena.concat(&[o, st, lb, it, a, pat, rb, f, c])
            }
            Type::MappedTuple {
                storage,
                pattern,
                iterable,
                elem,
            } => {
                let o = self.arena.text("(");
                let st = self.print_storage(&storage, true);
                let lb = self.arena.text("[");
                let it = self.print_expr(iterable);
                let a = self.arena.text(" as ");
                let pat = self.print_pattern(pattern);
                let rb = self.arena.text("]: ");
                let e = self.print_type(elem);
                let c = self.arena.text(")");
                self.arena.concat(&[o, st, lb, it, a, pat, rb, e, c])
            }
            Type::Callable(sig) => {
                let kw = if sig.is_ctl {
                    self.arena.text("ctl")
                } else {
                    self.arena.text("fn")
                };
                let rest = self.print_signature_parts(&sig, span.start, true, false);
                self.arena.group_concat(&[kw, rest])
            }
            Type::TypeFn {
                any_params,
                params,
                result,
            } => {
                let mut parts = Vec::new();
                parts.push(self.arena.text("type("));
                if any_params {
                    parts.push(self.arena.text(".."));
                } else {
                    for (idx, ty) in params.iter().enumerate() {
                        if idx > 0 {
                            parts.push(self.arena.text(", "));
                        }
                        parts.push(self.print_type(*ty));
                    }
                }
                parts.push(self.arena.text(") -> "));
                parts.push(self.print_type(result));
                self.arena.concat(&parts)
            }
            Type::CallablePattern {
                is_ctl,
                any_params,
                params,
                obligations,
                result_mode,
                result,
            } => {
                let mode_text = |m: Mode| match m {
                    Mode::Ref => "ref ",
                    Mode::Mut => "mut ",
                    Mode::Shared => "^mut ",
                    Mode::New => "new ",
                    Mode::Via => "via ",
                    _ => "",
                };
                let mut parts = Vec::new();
                parts.push(self.arena.text(if is_ctl { "ctl(" } else { "fn(" }));
                if any_params {
                    parts.push(self.arena.text(".."));
                } else {
                    for (idx, (mode, ty)) in params.iter().enumerate() {
                        if idx > 0 {
                            parts.push(self.arena.text(", "));
                        }
                        let mt = mode_text(*mode);
                        if !mt.is_empty() {
                            parts.push(self.arena.text(mt));
                        }
                        parts.push(self.print_type(*ty));
                    }
                }
                parts.push(self.arena.text(")"));
                let ob_doc = self.print_obligations(&obligations, span.end);
                if ob_doc != self.arena.empty() {
                    parts.push(self.arena.text(" "));
                    parts.push(ob_doc);
                }
                parts.push(self.arena.text(" -> "));
                if let Some(rm) = result_mode {
                    let mt = mode_text(rm);
                    if !mt.is_empty() {
                        parts.push(self.arena.text(mt));
                    }
                }
                parts.push(self.print_type(result));
                self.arena.concat(&parts)
            }
            Type::Unquote(expr_id) => {
                let l = self.arena.text("<");
                let e = self.print_expr(expr_id);
                let r = self.arena.text(">");
                self.arena.concat(&[l, e, r])
            }
            Type::Project { base, field } => {
                let b = self.print_type(base);
                let dot = self.arena.text(".");
                let m = self.print_member(&field);
                self.arena.concat(&[b, dot, m])
            }
            Type::Raw(base) => {
                let b = self.print_type(base);
                let suffix = self.arena.text("::_");
                self.arena.concat(&[b, suffix])
            }
            Type::NominalPattern { outer, payload } => {
                let mut parts = Vec::new();
                if let Some(name) = outer {
                    parts.push(self.arena.text("let "));
                    parts.push(self.arena.owned(name.value));
                } else {
                    parts.push(self.arena.text("_"));
                }
                parts.push(self.arena.text("::("));
                if !matches!(self.ast.ty(payload).value, Type::Unit) {
                    parts.push(self.print_type(payload));
                }
                parts.push(self.arena.text(")"));
                self.arena.concat(&parts)
            }
            Type::SumPattern {
                outer,
                variants,
                rest,
            } => {
                let mut parts = Vec::new();
                if let Some(name) = outer {
                    parts.push(self.arena.text("let "));
                    parts.push(self.arena.owned(name.value));
                } else {
                    parts.push(self.arena.text("_"));
                }
                parts.push(self.arena.text("::{ "));
                for (i, v) in variants.iter().enumerate() {
                    if i > 0 {
                        parts.push(self.arena.text(", "));
                    }
                    parts.push(self.arena.owned(v.name.value.clone()));
                    if let Some(args) = &v.payload {
                        parts.push(self.arena.text("("));
                        for (j, arg) in args.iter().enumerate() {
                            if j > 0 {
                                parts.push(self.arena.text(", "));
                            }
                            parts.push(self.print_type(*arg));
                        }
                        parts.push(self.arena.text(")"));
                    }
                }
                if rest {
                    if !variants.is_empty() {
                        parts.push(self.arena.text(", "));
                    }
                    parts.push(self.arena.text(".."));
                }
                parts.push(self.arena.text(" }"));
                self.arena.concat(&parts)
            }
            Type::TypeSet(members) => {
                let mut parts = Vec::new();
                for (i, m) in members.into_iter().enumerate() {
                    if i > 0 {
                        parts.push(self.arena.text(" | "));
                    }
                    parts.push(self.print_type(m));
                }
                self.arena.concat(&parts)
            }
            Type::Refined(base, preds) => {
                let mut parts = Vec::new();
                if let Some(b) = base {
                    parts.push(self.print_type(b));
                    for pred in preds {
                        parts.push(self.arena.text(" |> "));
                        parts.push(self.print_refinement_pred(&pred));
                    }
                } else {
                    for (idx, pred) in preds.iter().enumerate() {
                        if idx == 0 {
                            parts.push(self.arena.text("|> "));
                        } else {
                            parts.push(self.arena.text(" |> "));
                        }
                        parts.push(self.print_refinement_pred(pred));
                    }
                }
                self.arena.concat(&parts)
            }
            Type::Range {
                start,
                end,
                inclusive,
            } => {
                let mut parts = Vec::new();
                if let Some(s) = start {
                    parts.push(self.print_expr(s));
                }
                parts.push(self.arena.text(if inclusive { "..=" } else { ".." }));
                if let Some(e) = end {
                    parts.push(self.print_expr(e));
                }
                self.arena.concat(&parts)
            }
            Type::SizedArray { storage, len, elem } => {
                let mut parts = vec![self.arena.text("[")];
                if !storage.is_plain() {
                    parts.push(self.print_storage(&storage, false));
                    parts.push(self.arena.text("; "));
                }
                match len {
                    crate::syntax::ArrayLen::Expr(e) => parts.push(self.print_expr(e)),
                    crate::syntax::ArrayLen::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        if let Some(s) = start {
                            parts.push(self.print_expr(s));
                        }
                        parts.push(self.arena.text(if inclusive { "..=" } else { ".." }));
                        if let Some(e) = end {
                            parts.push(self.print_expr(e));
                        }
                    }
                    crate::syntax::ArrayLen::PatternBinding(name) => {
                        parts.push(self.arena.text("let "));
                        parts.push(self.arena.owned(name.value));
                    }
                    crate::syntax::ArrayLen::PatternWildcard => {
                        parts.push(self.arena.text("_"));
                    }
                }
                parts.push(self.arena.text("]"));
                parts.push(self.print_type(elem));
                self.arena.concat(&parts)
            }
            Type::Literal(lit) => self.print_literal(&lit),
            Type::StaticExpr(expr) => {
                if pdepth > 0 {
                    self.print_expr(expr)
                } else {
                    let l = self.arena.text("(");
                    let e = self.print_expr(expr);
                    let r = self.arena.text(")");
                    self.arena.concat(&[l, e, r])
                }
            }
        };

        self.wrap_parens(doc, pdepth)
    }

    pub(super) fn print_record_type(
        &mut self,
        fields: &[TypeField],
        tail: Option<&FieldTail>,
        span: Span,
    ) -> DocId {
        let mut items: Vec<(Span, DocId)> = Vec::new();
        let mut has_attrs = false;
        for f in fields {
            let mut fparts = Vec::new();
            if !f.attrs.is_empty() {
                has_attrs = true;
                let a_start = f.attrs.first().map_or(f.name.span.start, |&a| {
                    self.ast.expr(a).span.start.saturating_sub(5)
                });
                fparts.push(self.print_meta_attrs(a_start, f.name.span.start, &f.attrs));
                fparts.push(self.arena.hard_line());
            }
            if let Some(vis_str) = f.visibility.as_str() {
                fparts.push(self.arena.text(vis_str));
                fparts.push(self.arena.text(" "));
            }
            fparts.push(self.print_storage(&f.storage, true));
            fparts.push(self.arena.owned(f.name.value.clone()));
            if matches!(self.ast.ty(f.ty).value, Type::Refined(None, _)) {
                fparts.push(self.arena.text(" "));
            } else {
                fparts.push(self.arena.text(": "));
            }
            fparts.push(self.print_type(f.ty));
            if let Some(def) = f.default {
                fparts.push(self.arena.text(" = "));
                fparts.push(self.print_expr(def));
            }
            items.push((f.name.span, self.arena.concat(&fparts)));
        }
        if let Some(tail) = tail {
            match tail {
                FieldTail::Open => {
                    items.push((
                        Span::new(span.file, span.end.saturating_sub(3), span.end),
                        self.arena.text(".."),
                    ));
                }
                FieldTail::Named(name) => {
                    let prefix = if self.tokens.tail_has_let(
                        fields
                            .last()
                            .map_or(span.start, |f| self.ast.ty(f.ty).span.end),
                        name.span.start,
                    ) {
                        "..let "
                    } else {
                        ".."
                    };
                    let p = self.arena.text(prefix);
                    let n = self.arena.owned(name.value.clone());
                    items.push((name.span, self.arena.concat(&[p, n])));
                }
            }
        }
        let doc = self.print_delimited_list(".{", "}", items, span.start, span.end, true);
        if has_attrs {
            self.arena.group_forced(doc, true)
        } else {
            doc
        }
    }
}
