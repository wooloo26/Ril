use lang_source::span::Span;

use crate::{
    fmt::doc::DocId,
    syntax::{Pattern, PatternField, PatternId, RecordRest, Type},
};

use super::Printer;

impl<'src, 'a> Printer<'src, 'a> {
    pub(super) fn print_pattern(&mut self, id: PatternId) -> DocId {
        let spanned = self.ast.pattern(id);
        let span = spanned.span;
        let pat = spanned.value.clone();
        let self_is_parens = matches!(pat, Pattern::Unit | Pattern::Tuple(_));
        let pdepth = self.tokens.paren_depth(span, self_is_parens);

        let doc = match pat {
            Pattern::Wildcard => self.arena.text("_"),
            Pattern::Unit => self.arena.text("()"),
            Pattern::Binding(storage, name) => {
                let s = self.print_storage(&storage, true);
                let n = self.arena.owned(name.value);
                self.arena.concat(&[s, n])
            }
            Pattern::Literal(lit) => self.print_literal(&lit),
            Pattern::Or(alts) => {
                // Break AFTER `|` (parser/pattern.rs:15 has no continue_lines before `|`).
                let mut parts = Vec::new();
                for (i, a) in alts.into_iter().enumerate() {
                    if i > 0 {
                        parts.push(self.arena.text(" |"));
                        parts.push(self.arena.line());
                    }
                    parts.push(self.print_pattern(a));
                }
                self.arena.group_concat(&parts)
            }
            Pattern::Tuple(items) => {
                let docs: Vec<(Span, DocId)> = items
                    .iter()
                    .map(|&p| (self.ast.pattern(p).span, self.print_pattern(p)))
                    .collect();
                self.print_delimited_list("(", ")", docs, span.start, span.end, false)
            }
            Pattern::Slice { text, elements } => {
                let open = if text { "str[" } else { "[" };
                let docs: Vec<(Span, DocId)> = elements
                    .iter()
                    .map(|&p| (self.ast.pattern(p).span, self.print_pattern(p)))
                    .collect();
                self.print_delimited_list(open, "]", docs, span.start, span.end, false)
            }
            Pattern::Rest(name) => {
                if let Some(n) = name {
                    let dots = self.arena.text("..");
                    let nd = self.arena.owned(n.value);
                    self.arena.concat(&[dots, nd])
                } else {
                    self.arena.text("..")
                }
            }
            Pattern::Constructor(path, payload) => {
                let p = self.print_path(&path);
                if let Some(args) = payload {
                    let docs: Vec<(Span, DocId)> = args
                        .iter()
                        .map(|&a| (self.ast.pattern(a).span, self.print_pattern(a)))
                        .collect();
                    let list =
                        self.print_delimited_list("(", ")", docs, path.span.end, span.end, false);
                    self.arena.concat(&[p, list])
                } else {
                    p
                }
            }
            Pattern::Wrap(path, args) => {
                let p = self.print_path(&path);
                let col = self.arena.text("::");
                let docs: Vec<(Span, DocId)> = args
                    .iter()
                    .map(|&a| (self.ast.pattern(a).span, self.print_pattern(a)))
                    .collect();
                let list =
                    self.print_delimited_list("(", ")", docs, path.span.end, span.end, false);
                self.arena.concat(&[p, col, list])
            }
            Pattern::Record { fields, rest } => {
                let mut items: Vec<(Span, DocId)> = fields
                    .iter()
                    .map(|f| (f.name.span, self.print_pattern_field(f)))
                    .collect();
                match rest {
                    RecordRest::None => {}
                    RecordRest::Ignore => {
                        items.push((
                            Span::new(span.file, span.end.saturating_sub(3), span.end),
                            self.arena.text(".."),
                        ));
                    }
                    RecordRest::Bind(name) => {
                        let dots = self.arena.text("..");
                        let nm = self.arena.owned(name.value);
                        items.push((name.span, self.arena.concat(&[dots, nm])));
                    }
                }
                self.print_delimited_list(".{", "}", items, span.start, span.end, true)
            }
            Pattern::Range {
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
            Pattern::RangeBind { lo, hi, inclusive } => {
                let l = self.arena.owned(lo.value);
                let op = self.arena.text(if inclusive { "..=" } else { ".." });
                let h = self.arena.owned(hi.value);
                self.arena.concat(&[l, op, h])
            }
            Pattern::Subset { ty, binding } => {
                let t = self.print_type(ty);
                let a = self.arena.text(" as ");
                let bd = self.print_pattern(binding);
                self.arena.concat(&[t, a, bd])
            }
            Pattern::Typed { pattern, ty } => {
                let p = self.print_pattern(pattern);
                let c = if matches!(self.ast.ty(ty).value, Type::Refined(None, _)) {
                    self.arena.text(" ")
                } else {
                    self.arena.text(": ")
                };
                let t = self.print_type(ty);
                self.arena.concat(&[p, c, t])
            }
            Pattern::Type(ty_id) => {
                let l = self.arena.text("<");
                let t = self.print_type(ty_id);
                let r = self.arena.text(">");
                self.arena.concat(&[l, t, r])
            }
            Pattern::TypeBinding(name) => {
                let l = self.arena.text("let ");
                let n = self.arena.owned(name.value);
                self.arena.concat(&[l, n])
            }
        };

        self.wrap_parens(doc, pdepth)
    }

    fn print_pattern_field(&mut self, f: &PatternField) -> DocId {
        let mut parts = vec![
            self.print_storage(&f.storage, true),
            self.arena.owned(f.name.value.clone()),
        ];
        if let Some(pat) = f.pattern {
            parts.push(self.arena.text(": "));
            parts.push(self.print_pattern(pat));
        }
        self.arena.concat(&parts)
    }
}
