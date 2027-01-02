#![allow(clippy::expect_used, clippy::panic)]

use std::{
    io::Write as _,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

use lang_source::span::{FileId, SourceFile, Span};
use lang_syntax::{
    lexer,
    macro_syntax::{InputKind, InputType, MacroExpression, MacroParameterType},
    parser::{self, FileKind},
    syntax::{
        AccessorStep, Argument, ArrayLen, Ast, Condition, ConditionItem, Expr, ExprId, FieldTail,
        GenericArg, GenericParam, GuardArm, Handler, ImportTarget, InTarget, Literal, LiteralKind,
        MatchArm, Member, Mode, Name, Obligations, Parameter, Path as AstPath, Pattern, PatternId,
        QuoteTarget, RecordRest, RefinementPred, RepVisibility, Signature, StateKind, StmtId,
        StmtKind, Storage, StringPart, Transfer, Type, TypeDefinition, TypeField, TypeId, TypeKind,
        Variant, Visibility, WhereProof, WhereProofKind,
    },
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

fn kind_arg(kind: FileKind) -> &'static str {
    match kind {
        FileKind::Module => "module",
        FileKind::Interface => "interface",
        FileKind::Executable => "executable",
        FileKind::Snippet => "snippet",
    }
}

/// Canonical dual-lane 32-bit FNV-1a structural AST hasher matching `compiler/src/ast/hash.ril`.
struct AstHasher<'source> {
    source: &'source SourceFile,
    tokens: &'source [lexer::Token],
    compare_layout: bool,
    h1: u64,
    h2: u64,
}

impl<'source> AstHasher<'source> {
    const MASK: u64 = 0xFFFF_FFFF;

    const fn new(source: &'source SourceFile, tokens: &'source [lexer::Token]) -> Self {
        Self {
            source,
            tokens,
            h1: 2_166_136_261,
            compare_layout: true,
            h2: 3_326_293_297,
        }
    }

    fn finish(self) -> String {
        format!("{}_{}", self.h1, self.h2)
    }

    fn mix(&mut self, x: usize) {
        let v = (x as u64) & Self::MASK;
        self.h1 = ((self.h1 ^ v).wrapping_mul(16_777_619)) & Self::MASK;
        self.h2 = ((self.h2 ^ v).wrapping_mul(33_554_467)) & Self::MASK;
    }

    fn mix_bool(&mut self, b: bool) {
        self.mix(usize::from(b));
    }

    fn mix_str(&mut self, s: &str) {
        let raw = s.as_bytes();
        self.mix(raw.len());
        for &b in raw {
            self.mix(usize::from(b));
        }
    }

    fn mix_span(&mut self, sp: Span) {
        if self.compare_layout {
            self.mix(sp.start);
            self.mix(sp.end);
        }
    }

    fn mix_name(&mut self, name: &Name) {
        self.mix_str(&name.value);
        self.mix_span(name.span);
    }

    fn mix_opt_name(&mut self, opt: Option<&Name>) {
        match opt {
            Some(n) => {
                self.mix(1);
                self.mix_name(n);
            }
            None => self.mix(0),
        }
    }

    fn mix_vis(&mut self, v: Visibility) {
        self.mix(match v {
            Visibility::Private => 0,
            Visibility::Package => 1,
            Visibility::Public => 2,
        });
    }

    fn mix_rep_vis(&mut self, v: RepVisibility) {
        self.mix(match v {
            RepVisibility::Transparent => 0,
            RepVisibility::Package => 1,
            RepVisibility::Sub => 2,
        });
    }

    fn mix_mode(&mut self, m: Mode) {
        self.mix(match m {
            Mode::Plain => 0,
            Mode::Ref => 1,
            Mode::Mut => 2,
            Mode::Shared => 3,
            Mode::New => 4,
            Mode::Via => 5,
        });
    }

    fn mix_state_kind(&mut self, k: StateKind) {
        self.mix(match k {
            StateKind::Environment => 0,
            StateKind::NoUp => 1,
            StateKind::Detach => 2,
            StateKind::Env => 3,
        });
    }

    fn mix_type_kind(&mut self, k: TypeKind) {
        self.mix(match k {
            TypeKind::Alias => 0,
            TypeKind::Nominal => 1,
        });
    }

    fn mix_literal(&mut self, lit: &Literal) {
        self.mix(match lit.kind {
            LiteralKind::Bool => 0,
            LiteralKind::Int => 1,
            LiteralKind::Char => 2,
            LiteralKind::F64 => 3,
            LiteralKind::String => 4,
            LiteralKind::RawString => 5,
            LiteralKind::Bytes => 6,
            LiteralKind::RawBytes => 7,
        });
        self.mix_str(&lit.text);
    }

    fn hash_path(&mut self, ast: &Ast, p: &AstPath) {
        self.mix_span(p.span);
        self.mix(p.segments.len());
        for seg in &p.segments {
            self.mix_name(&seg.name);
            self.mix(seg.arguments.len());
            for arg in &seg.arguments {
                self.hash_generic_arg(ast, arg);
            }
        }
    }

    fn hash_paths(&mut self, ast: &Ast, paths: &[AstPath]) {
        self.mix(paths.len());
        for p in paths {
            self.hash_path(ast, p);
        }
    }

    fn hash_opt_path(&mut self, ast: &Ast, opt: Option<&AstPath>) {
        match opt {
            Some(p) => {
                self.mix(1);
                self.hash_path(ast, p);
            }
            None => self.mix(0),
        }
    }

    fn hash_opt_expr(&mut self, ast: &Ast, opt: Option<ExprId>) {
        match opt {
            Some(id) => {
                self.mix(1);
                self.hash_expr(ast, id);
            }
            None => self.mix(0),
        }
    }

    fn hash_opt_ty(&mut self, ast: &Ast, opt: Option<TypeId>) {
        match opt {
            Some(id) => {
                self.mix(1);
                self.hash_ty(ast, id);
            }
            None => self.mix(0),
        }
    }

    fn hash_opt_pat(&mut self, ast: &Ast, opt: Option<PatternId>) {
        match opt {
            Some(id) => {
                self.mix(1);
                self.hash_pat(ast, id);
            }
            None => self.mix(0),
        }
    }

    fn hash_exprs(&mut self, ast: &Ast, xs: &[ExprId]) {
        self.mix(xs.len());
        for &id in xs {
            self.hash_expr(ast, id);
        }
    }

    fn hash_tys(&mut self, ast: &Ast, xs: &[TypeId]) {
        self.mix(xs.len());
        for &id in xs {
            self.hash_ty(ast, id);
        }
    }

    fn hash_pats(&mut self, ast: &Ast, xs: &[PatternId]) {
        self.mix(xs.len());
        for &id in xs {
            self.hash_pat(ast, id);
        }
    }

    fn hash_stmts(&mut self, ast: &Ast, xs: &[StmtId]) {
        self.mix(xs.len());
        for &id in xs {
            self.hash_stmt(ast, id);
        }
    }

    fn hash_macro_insertions(&mut self, ast: &Ast) {
        use lang_syntax::macro_syntax::MacroPosition;
        self.mix(ast.macro_insertions().len());
        for insertion in ast.macro_insertions() {
            self.mix(match insertion.position {
                MacroPosition::MatchArms => 1,
                MacroPosition::Variants => 2,
                MacroPosition::ForeignFunctions => 3,
                MacroPosition::Statements => 4,
                MacroPosition::Declarations => 5,
                MacroPosition::RecordFields => 6,
                MacroPosition::RecordValues => 7,
                MacroPosition::TupleTypes => 8,
                MacroPosition::TupleValues => 9,
                MacroPosition::Type => 10,
                MacroPosition::Pattern => 11,
            });
            self.mix_span(insertion.opening);
            self.mix(insertion.index);
            self.hash_expr(ast, insertion.expression);
        }
    }

    fn hash_storage(&mut self, ast: &Ast, st: &Storage) {
        self.mix_bool(st.variable);
        self.mix_mode(st.mode);
        self.hash_opt_path(ast, st.slot_path.as_ref());
        self.hash_opt_path(ast, st.mode_path.as_ref());
        self.hash_opt_expr(ast, st.slot_expr);
        self.hash_opt_expr(ast, st.access_expr);
        self.mix_bool(st.bind_slot);
        self.mix_bool(st.bind_mode);
    }

    fn hash_generic_arg(&mut self, ast: &Ast, arg: &GenericArg) {
        match arg {
            GenericArg::Type(t) => {
                self.mix(1);
                self.hash_ty(ast, *t);
            }
            GenericArg::Value(e) => {
                self.mix(2);
                self.hash_expr(ast, *e);
            }
            GenericArg::Mode(st) => {
                self.mix(3);
                self.hash_storage(ast, st);
            }
            GenericArg::Effect(paths, sp) => {
                self.mix(4);
                self.hash_paths(ast, paths);
                self.mix_span(*sp);
            }
        }
    }

    fn hash_generic_params(&mut self, ast: &Ast, params: &[GenericParam]) {
        self.mix(params.len());
        for gp in params {
            self.mix_name(&gp.name);
            self.mix_bool(gp.is_effect);
            self.hash_tys(ast, &gp.bound);
            match &gp.default {
                Some(d) => {
                    self.mix(1);
                    self.hash_generic_arg(ast, d);
                }
                None => self.mix(0),
            }
        }
    }

    fn hash_args(&mut self, ast: &Ast, args: &[Argument]) {
        self.mix(args.len());
        for a in args {
            self.mix_opt_name(a.name.as_ref());
            self.mix_mode(a.mode);
            self.hash_expr(ast, a.value);
        }
    }

    fn hash_params(&mut self, ast: &Ast, params: &[Parameter]) {
        self.mix(params.len());
        for p in params {
            self.mix_opt_name(p.name.as_ref());
            self.hash_opt_pat(ast, p.pattern);
            self.mix_bool(p.is_meta);
            self.mix_mode(p.mode);
            self.hash_opt_ty(ast, p.ty);
            self.hash_opt_expr(ast, p.default);
        }
    }

    fn hash_obligations(&mut self, ast: &Ast, ob: &Obligations) {
        self.hash_paths(ast, &ob.effects);
        self.mix_bool(ob.open_effects);
        self.hash_paths(ast, &ob.forbids);
        self.hash_paths(ast, &ob.with_effects);
        self.mix(ob.state.len());
        for cl in &ob.state {
            self.mix_state_kind(cl.kind);
            self.mix_span(cl.span);
            self.mix(cl.bindings.len());
            for (s, p) in &cl.bindings {
                self.hash_storage(ast, s);
                self.hash_path(ast, p);
            }
        }
        self.mix_bool(ob.open_state);
    }

    fn hash_refinement_pred(&mut self, ast: &Ast, pred: &RefinementPred) {
        match pred {
            RefinementPred::Named(p) => {
                self.mix(1);
                self.hash_path(ast, p);
            }
            RefinementPred::Expr(e) => {
                self.mix(2);
                self.hash_expr(ast, *e);
            }
            RefinementPred::Lambda { param, body, span } => {
                self.mix(3);
                self.mix_name(param);
                self.hash_expr(ast, *body);
                self.mix_span(*span);
            }
            RefinementPred::Range {
                start,
                end,
                inclusive,
                span,
            } => {
                self.mix(4);
                self.hash_opt_expr(ast, *start);
                self.hash_opt_expr(ast, *end);
                self.mix_bool(*inclusive);
                self.mix_span(*span);
            }
            RefinementPred::In { target, span } => {
                self.mix(5);
                match target {
                    InTarget::Range {
                        start,
                        end,
                        inclusive,
                        span: rspan,
                    } => {
                        self.mix(1);
                        self.hash_opt_expr(ast, *start);
                        self.hash_opt_expr(ast, *end);
                        self.mix_bool(*inclusive);
                        self.mix_span(*rspan);
                    }
                    InTarget::Expr(e) => {
                        self.mix(2);
                        self.hash_expr(ast, *e);
                    }
                }
                self.mix_span(*span);
            }
        }
    }

    fn hash_where_proofs(&mut self, ast: &Ast, proofs: &[WhereProof]) {
        self.mix(proofs.len());
        for wp in proofs {
            match &wp.kind {
                WhereProofKind::Entry(pred) => {
                    self.mix(0);
                    self.hash_refinement_pred(ast, pred);
                }
                WhereProofKind::Exit(pred) => {
                    self.mix(1);
                    self.hash_refinement_pred(ast, pred);
                }
                WhereProofKind::Recur(measures) => {
                    self.mix(2);
                    self.hash_exprs(ast, measures);
                }
            }
            self.mix_span(wp.span);
        }
    }

    fn hash_signature(&mut self, ast: &Ast, sig: &Signature) {
        self.mix_bool(sig.is_ctl);
        self.mix_bool(sig.is_linear);
        self.hash_params(ast, &sig.params);
        self.hash_obligations(ast, &sig.obligations);
        self.mix_mode(sig.result_mode);
        self.mix(sig.result_sources.len());
        for src in &sig.result_sources {
            self.mix_name(src);
        }
        self.mix(sig.result_contained.len());
        for (st, path) in &sig.result_contained {
            self.hash_storage(ast, st);
            self.hash_path(ast, path);
        }
        self.hash_opt_ty(ast, sig.result);
        self.hash_where_proofs(ast, &sig.where_proofs);
    }

    fn hash_handler(&mut self, ast: &Ast, hd: &Handler) {
        self.mix_bool(hd.is_ctl);
        self.hash_path(ast, &hd.operation);
        self.mix_mode(hd.mode);
        self.hash_expr(ast, hd.value);
    }

    fn hash_member(&mut self, ast: &Ast, m: &Member) {
        match m {
            Member::Name(n) => {
                self.mix(1);
                self.mix_name(n);
            }
            Member::Index(n) => {
                self.mix(2);
                self.mix_name(n);
            }
            Member::Computed(e) => {
                self.mix(3);
                self.hash_expr(ast, *e);
            }
        }
    }

    fn hash_condition(&mut self, ast: &Ast, cond: &Condition) {
        self.mix_span(cond.span);
        self.mix(cond.items.len());
        for item in &cond.items {
            match item {
                ConditionItem::Expr(e) => {
                    self.mix(1);
                    self.hash_expr(ast, *e);
                }
                ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    span,
                } => {
                    self.mix(2);
                    self.mix_mode(*mode);
                    self.hash_pat(ast, *pattern);
                    self.hash_expr(ast, *value);
                    self.mix_span(*span);
                }
            }
        }
    }

    fn hash_type_field(&mut self, ast: &Ast, f: &TypeField) {
        self.mix_name(&f.name);
        self.mix_rep_vis(f.visibility);
        self.hash_storage(ast, &f.storage);
        self.hash_ty(ast, f.ty);
        self.hash_opt_expr(ast, f.default);
        self.hash_exprs(ast, &f.attrs);
    }

    fn hash_type_fn_return(&mut self, ast: &Ast, ret: &lang_syntax::syntax::TypeFnReturn) {
        match ret {
            lang_syntax::syntax::TypeFnReturn::Type(t) => {
                self.mix(1);
                self.hash_ty(ast, *t);
            }
            lang_syntax::syntax::TypeFnReturn::Nominal => self.mix(2),
            lang_syntax::syntax::TypeFnReturn::Sum => self.mix(3),
        }
    }

    fn hash_variant(&mut self, ast: &Ast, v: &Variant) {
        match v {
            Variant::Constructor {
                name,
                payload,
                result,
                attrs,
            } => {
                self.mix(1);
                self.mix_name(name);
                match payload {
                    Some(ts) => {
                        self.mix(1);
                        self.mix(ts.len());
                        for (st, t) in ts {
                            self.hash_storage(ast, st);
                            self.hash_ty(ast, *t);
                        }
                    }
                    None => self.mix(0),
                }
                self.hash_opt_ty(ast, *result);
                self.hash_exprs(ast, attrs);
            }
            Variant::Spread(t) => {
                self.mix(2);
                self.hash_ty(ast, *t);
            }
        }
    }

    fn hash_macro_tokens(&mut self, span: Span) {
        let start = self
            .tokens
            .partition_point(|token| token.span.start < span.start);
        let tokens = self
            .tokens
            .get(start..)
            .unwrap_or_default()
            .iter()
            .take_while(|token| token.span.end <= span.end)
            .filter(|token| !matches!(token.kind, lexer::Kind::Eof | lexer::Kind::Newline));
        self.mix(tokens.clone().count());
        for &token in tokens {
            self.mix_str(token.text(self.source));
        }
    }

    fn hash_macro_input(&mut self, ast: &Ast, input: &InputType) {
        self.mix(match input.kind {
            InputKind::Value => 0,
            InputKind::Static => 1,
            InputKind::Quote => 2,
        });
        self.hash_ty(ast, input.ty);
    }

    fn hash_stmt(&mut self, ast: &Ast, id: StmtId) {
        let node = ast.stmt(id);
        self.mix_span(node.span);
        let st = &node.value;
        self.mix_vis(st.visibility);
        self.hash_exprs(ast, &st.attrs);
        match &st.kind {
            StmtKind::Macro(declaration) => {
                self.mix(16);
                self.mix_bool(declaration.is_template);
                self.mix_name(&declaration.name);
                self.hash_generic_params(ast, &declaration.generics);
                self.mix(declaration.parameters.len());
                for parameter in &declaration.parameters {
                    self.mix_name(&parameter.name);
                    match &parameter.ty {
                        MacroParameterType::Input(input) => {
                            self.mix(0);
                            self.hash_macro_input(ast, input);
                        }
                        MacroParameterType::Generator { inputs, result, .. } => {
                            self.mix(1);
                            self.mix(inputs.len());
                            for input in inputs {
                                self.hash_macro_input(ast, input);
                            }
                            self.hash_ty(ast, *result);
                        }
                    }
                }
                self.hash_ty(ast, declaration.result);
                self.mix_span(declaration.body.span());
                self.hash_macro_tokens(declaration.body.span());
            }
            StmtKind::Function(f) => {
                self.mix(1);
                self.mix_name(&f.name);
                self.mix_bool(f.is_meta);
                self.mix_bool(f.is_with);
                self.mix_mode(f.write_mode);
                self.hash_generic_params(ast, &f.generics);
                self.hash_signature(ast, &f.signature);
                self.hash_stmts(ast, &f.helpers);
                self.hash_opt_expr(ast, f.body);
            }
            StmtKind::Type(td) => {
                self.mix(2);
                self.mix_name(&td.name);
                self.mix_type_kind(td.kind);
                self.mix_rep_vis(td.rep_vis);
                self.mix_bool(td.is_linear);
                self.hash_generic_params(ast, &td.generics);
                match &td.definition {
                    TypeDefinition::Data(t) => {
                        self.mix(1);
                        self.hash_ty(ast, *t);
                    }
                    TypeDefinition::Function(ps, ret, body) => {
                        self.mix(2);
                        self.hash_generic_params(ast, ps);
                        self.hash_type_fn_return(ast, ret);
                        self.hash_expr(ast, *body);
                    }
                    TypeDefinition::BuiltinFunction(ps, ret) => {
                        self.mix(3);
                        self.hash_generic_params(ast, ps);
                        self.hash_type_fn_return(ast, ret);
                    }
                    TypeDefinition::Sum(vs) => {
                        self.mix(4);
                        self.mix(vs.len());
                        for v in vs {
                            self.hash_variant(ast, v);
                        }
                    }
                    TypeDefinition::Unit => self.mix(5),
                    TypeDefinition::Sealed => self.mix(6),
                }
            }
            StmtKind::Effect {
                name,
                rep_vis,
                is_ctl,
                generics,
                operations,
            } => {
                self.mix(3);
                self.mix_name(name);
                self.mix_rep_vis(*rep_vis);
                self.mix_bool(*is_ctl);
                self.hash_generic_params(ast, generics);
                self.hash_stmts(ast, operations);
            }
            StmtKind::EffectAlias {
                name,
                generics,
                items,
            } => {
                self.mix(14);
                self.mix_name(name);
                self.hash_generic_params(ast, generics);
                self.hash_paths(ast, items);
            }
            StmtKind::Sub { name, items } => {
                self.mix(4);
                self.mix_name(name);
                self.hash_stmts(ast, items);
            }
            StmtKind::ModuleForbids(forbids) => {
                self.mix(15);
                self.hash_paths(ast, forbids);
            }
            StmtKind::Import(imp) => {
                self.mix(5);
                match &imp.file {
                    Some(fs) => {
                        self.mix(1);
                        self.mix(fs.len());
                        for f in fs {
                            self.mix_name(f);
                        }
                    }
                    None => self.mix(0),
                }
                self.mix(imp.modules.len());
                for m in &imp.modules {
                    self.mix_name(m);
                }
                match &imp.target {
                    ImportTarget::Module(alias) => {
                        self.mix(1);
                        self.mix_opt_name(alias.as_ref());
                    }
                    ImportTarget::Items(items) => {
                        self.mix(2);
                        self.mix(items.len());
                        for (n, a) in items {
                            self.mix_name(n);
                            self.mix_opt_name(a.as_ref());
                        }
                    }
                    ImportTarget::Glob => self.mix(3),
                }
            }
            StmtKind::Binding(b) => {
                self.mix(7);
                self.hash_storage(ast, &b.storage);
                self.hash_pat(ast, b.pattern);
                self.hash_opt_ty(ast, b.ty);
                self.hash_opt_expr(ast, b.value);
                self.hash_opt_expr(ast, b.fallback);
                self.mix_bool(b.is_meta);
            }
            StmtKind::Defer {
                guarded,
                target,
                body,
            } => {
                self.mix(8);
                self.mix_bool(*guarded);
                self.mix_opt_name(target.as_ref());
                self.hash_expr(ast, *body);
            }
            StmtKind::With(hds) => {
                self.mix(9);
                self.mix(hds.len());
                for hd in hds {
                    self.hash_handler(ast, hd);
                }
            }
            StmtKind::WithCall { call, binding } => {
                self.mix(10);
                self.hash_expr(ast, *call);
                match binding {
                    Some(pat) => {
                        self.mix(1);
                        self.hash_pat(ast, *pat);
                    }
                    None => self.mix(0),
                }
            }
            StmtKind::Expr(e) => {
                self.mix(11);
                self.hash_expr(ast, *e);
            }
            StmtKind::ForeignUse {
                name,
                target,
                target_span,
                module_override,
                items,
            } => {
                self.mix(13);
                self.mix_name(name);
                self.mix_span(*target_span);
                self.mix(target.len());
                for seg in target {
                    self.mix_name(seg);
                }
                match module_override {
                    Some((spec, span)) => {
                        self.mix(1);
                        self.mix_str(spec);
                        self.mix_span(*span);
                    }
                    None => self.mix(0),
                }
                self.mix(items.len());
                for &item in items {
                    self.hash_stmt(ast, item);
                }
            }
            StmtKind::Error => self.mix(12),
        }
    }

    fn hash_ty(&mut self, ast: &Ast, id: TypeId) {
        let node = ast.ty(id);
        self.mix_span(node.span);
        match &node.value {
            Type::PatternBinding(n) => {
                self.mix(1);
                self.mix_name(n);
            }
            Type::PatternWildcard => self.mix(2),
            Type::PatternLiteral(l) => {
                self.mix(3);
                self.mix_literal(l);
            }
            Type::Named(p) => {
                self.mix(4);
                self.hash_path(ast, p);
            }
            Type::Unit => self.mix(5),
            Type::Tuple(elems) => {
                self.mix(6);
                self.mix(elems.len());
                for (st, t) in elems {
                    self.hash_storage(ast, st);
                    self.hash_ty(ast, *t);
                }
            }
            Type::TupleAny => self.mix(7),
            Type::Array(st, t) => {
                self.mix(8);
                self.hash_storage(ast, st);
                self.hash_ty(ast, *t);
            }
            Type::Map(k, st, v) => {
                self.mix(9);
                self.hash_ty(ast, *k);
                self.hash_storage(ast, st);
                self.hash_ty(ast, *v);
            }
            Type::Result(ok_t, err_t) => {
                self.mix(10);
                self.hash_ty(ast, *ok_t);
                self.hash_ty(ast, *err_t);
            }
            Type::Option(t) => {
                self.mix(11);
                self.hash_ty(ast, *t);
            }
            Type::Record { fields, tail } => {
                self.mix(12);
                self.mix(fields.len());
                for f in fields {
                    self.hash_type_field(ast, f);
                }
                match tail {
                    Some(FieldTail::Open) => self.mix(1),
                    Some(FieldTail::Named(n)) => {
                        self.mix(2);
                        self.mix_name(n);
                    }
                    None => self.mix(0),
                }
            }
            Type::Mapped {
                storage,
                pattern,
                iterable,
                key,
                field,
            } => {
                self.mix(13);
                self.hash_storage(ast, storage);
                self.hash_pat(ast, *pattern);
                self.hash_expr(ast, *iterable);
                self.hash_expr(ast, *key);
                self.hash_ty(ast, *field);
            }
            Type::MappedTuple {
                storage,
                pattern,
                iterable,
                elem,
            } => {
                self.mix(14);
                self.hash_storage(ast, storage);
                self.hash_pat(ast, *pattern);
                self.hash_expr(ast, *iterable);
                self.hash_ty(ast, *elem);
            }
            Type::Callable(sig) => {
                self.mix(15);
                self.hash_signature(ast, sig);
            }
            Type::TypeFn {
                any_params,
                params,
                result,
            } => {
                self.mix(16);
                self.mix_bool(*any_params);
                self.hash_tys(ast, params);
                self.hash_ty(ast, *result);
            }
            Type::CallablePattern {
                any_params,
                params,
                obligations,
                result_mode,
                result,
            } => {
                self.mix(17);
                self.mix_bool(*any_params);
                self.mix(params.len());
                for (m, t) in params {
                    self.mix_mode(*m);
                    self.hash_ty(ast, *t);
                }
                self.hash_obligations(ast, obligations);
                match result_mode {
                    Some(m) => {
                        self.mix(1);
                        self.mix_mode(*m);
                    }
                    None => self.mix(0),
                }
                self.hash_ty(ast, *result);
            }
            Type::Project { base, field } => {
                self.mix(19);
                self.hash_ty(ast, *base);
                self.hash_member(ast, field);
            }
            Type::Raw(t) => {
                self.mix(20);
                self.hash_ty(ast, *t);
            }
            Type::NominalPattern { outer, payload } => {
                self.mix(21);
                self.mix_opt_name(outer.as_ref());
                self.hash_ty(ast, *payload);
            }
            Type::SumPattern {
                outer,
                variants,
                rest,
            } => {
                self.mix(22);
                self.mix_opt_name(outer.as_ref());
                self.mix(variants.len());
                for v in variants {
                    self.mix_name(&v.name);
                    match &v.payload {
                        Some(ts) => {
                            self.mix(1);
                            self.hash_tys(ast, ts);
                        }
                        None => self.mix(0),
                    }
                }
                self.mix_bool(*rest);
            }
            Type::TypeSet(ts) => {
                self.mix(23);
                self.hash_tys(ast, ts);
            }
            Type::Refined(base, preds) => {
                self.mix(24);
                self.hash_opt_ty(ast, *base);
                self.mix(preds.len());
                for pred in preds {
                    self.hash_refinement_pred(ast, pred);
                }
            }
            Type::Range {
                start,
                end,
                inclusive,
            } => {
                self.mix(25);
                self.hash_opt_expr(ast, *start);
                self.hash_opt_expr(ast, *end);
                self.mix_bool(*inclusive);
            }
            Type::SizedArray { storage, len, elem } => {
                self.mix(26);
                self.hash_storage(ast, storage);
                match len {
                    ArrayLen::Expr(e) => {
                        self.mix(1);
                        self.hash_expr(ast, *e);
                    }
                    ArrayLen::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        self.mix(2);
                        self.hash_opt_expr(ast, *start);
                        self.hash_opt_expr(ast, *end);
                        self.mix_bool(*inclusive);
                    }
                    ArrayLen::PatternBinding(n) => {
                        self.mix(3);
                        self.mix_name(n);
                    }
                    ArrayLen::PatternWildcard => self.mix(4),
                }
                self.hash_ty(ast, *elem);
            }
            Type::Literal(l) => {
                self.mix(27);
                self.mix_literal(l);
            }
            Type::Macro(e) => {
                self.mix(31);
                self.hash_expr(ast, *e);
            }
            Type::StaticExpr(e) => {
                self.mix(28);
                self.hash_expr(ast, *e);
            }
            Type::TypeValue(inner) => {
                self.mix(29);
                self.hash_opt_ty(ast, *inner);
            }
            Type::SumLiteral(items) => {
                self.mix(30);
                self.mix(items.len());
                for item in items {
                    match item {
                        lang_syntax::syntax::SumLiteralItem::Static(v) => {
                            self.mix(1);
                            self.hash_variant(ast, v);
                        }
                        _ => panic!("surface parser created an internal sum expansion"),
                    }
                }
            }
        }
    }

    fn hash_expr(&mut self, ast: &Ast, id: ExprId) {
        let node = ast.expr(id);
        self.mix_span(node.span);
        // Formatting may insert parentheses, but never change a safe-navigation boundary.
        if self.compare_layout {
            self.mix_bool(ast.is_grouped(id));
        } else if matches!(
            node.value,
            Expr::Member { .. } | Expr::Index { .. } | Expr::Raw { .. }
        ) {
            self.mix(ast.navigation_chain(id).map_or(0, |(_, steps)| steps.len()));
        }
        match &node.value {
            Expr::Macro(expression) => {
                self.mix(43);
                match expression.as_ref() {
                    MacroExpression::Block(id) => {
                        self.mix(4);
                        self.hash_expr(ast, *id);
                    }
                    MacroExpression::Call(call) => {
                        self.mix(0);
                        if let Some(locals) = &call.block {
                            self.mix(4);
                            self.hash_stmts(ast, locals);
                        }
                        self.hash_path(ast, &call.path);
                        self.mix(call.arguments.len());
                        for input in &call.arguments {
                            self.mix_bool(input.quote.is_some());
                            if let Some(span) = input.quote {
                                self.mix_span(span);
                            }
                            self.mix_opt_name(input.argument.name.as_ref());
                            self.mix_mode(input.argument.mode);
                            self.hash_expr(ast, input.argument.value);
                        }
                        self.mix_bool(call.body.is_some());
                        if let Some(body) = &call.body {
                            self.mix_span(body.span());
                        }
                    }
                    MacroExpression::FunctionBody { path, body } => {
                        self.mix(1);
                        self.hash_path(ast, path);
                        self.mix_span(body.span());
                    }
                    MacroExpression::Template(group) => {
                        self.mix(2);
                        self.mix_span(group.span());
                    }
                    MacroExpression::Splice(group) => {
                        self.mix(3);
                        self.mix_span(group.span());
                    }
                }
                match expression.as_ref() {
                    MacroExpression::Call(call) if !self.compare_layout && call.block.is_some() => {
                        self.mix_bool(
                            call.arguments
                                .first()
                                .is_some_and(|arg| arg.argument.pipe_span.is_some()),
                        );
                        if let Some(body) = &call.body {
                            self.hash_macro_tokens(body.span());
                        }
                    }
                    MacroExpression::Block(_) if !self.compare_layout => {}
                    _ => self.hash_macro_tokens(node.span),
                }
            }
            Expr::Path(p) => {
                self.mix(1);
                self.hash_path(ast, p);
            }
            Expr::Unit => self.mix(2),
            Expr::Literal(l) => {
                self.mix(3);
                self.mix_literal(l);
            }
            Expr::Interpolated(parts) => {
                self.mix(4);
                self.mix(parts.len());
                for part in parts {
                    match part {
                        StringPart::Text(s) => {
                            self.mix(1);
                            self.mix_str(s);
                        }
                        StringPart::Interpolation(e) => {
                            self.mix(2);
                            self.hash_expr(ast, *e);
                        }
                    }
                }
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                self.mix(5);
                self.hash_stmts(ast, statements);
                self.hash_stmts(ast, helpers);
            }
            Expr::Derive {
                base,
                draft,
                body,
                shorthand,
                pipe_span,
            } => {
                self.mix(7);
                self.hash_expr(ast, *base);
                self.mix_name(draft);
                self.hash_expr(ast, *body);
                self.mix_bool(*shorthand);
                self.mix_bool(pipe_span.is_some());
            }
            Expr::Unary { op, value } => {
                self.mix(8);
                self.mix_name(op);
                self.hash_expr(ast, *value);
            }
            Expr::Binary { op, left, right } => {
                self.mix(9);
                self.mix_name(op);
                self.hash_expr(ast, *left);
                self.hash_expr(ast, *right);
            }
            Expr::Cast { value, target } => {
                self.mix(10);
                self.hash_expr(ast, *value);
                self.hash_ty(ast, *target);
            }
            Expr::Pipeline {
                value,
                pipe_span,
                mode,
                target,
                propagate,
                ..
            } => {
                self.mix(11);
                self.hash_expr(ast, *value);
                self.mix_span(*pipe_span);
                self.mix_mode(*mode);
                self.hash_expr(ast, *target);
                self.mix_bool(propagate.is_some());
                if let Some(marker) = propagate {
                    self.mix_span(*marker);
                }
            }
            Expr::In {
                value,
                target,
                pipe_span,
            } => {
                self.mix(12);
                self.hash_expr(ast, *value);
                match target {
                    InTarget::Range {
                        start,
                        end,
                        inclusive,
                        span,
                    } => {
                        self.mix(1);
                        self.hash_opt_expr(ast, *start);
                        self.hash_opt_expr(ast, *end);
                        self.mix_bool(*inclusive);
                        self.mix_span(*span);
                    }
                    InTarget::Expr(e) => {
                        self.mix(2);
                        self.hash_expr(ast, *e);
                    }
                }
                self.mix_bool(pipe_span.is_some());
            }
            Expr::Member { base, member, safe } => {
                self.mix(13);
                self.hash_expr(ast, *base);
                self.hash_member(ast, member);
                self.mix_bool(*safe);
            }
            Expr::Raw { base, safe } => {
                self.mix(14);
                self.hash_expr(ast, *base);
                self.mix_bool(*safe);
            }
            Expr::Index { base, index, safe } => {
                self.mix(15);
                self.hash_expr(ast, *base);
                self.hash_expr(ast, *index);
                self.mix_bool(*safe);
            }
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                self.mix(16);
                self.hash_opt_expr(ast, *start);
                self.hash_opt_expr(ast, *end);
                self.mix_bool(*inclusive);
            }
            Expr::Call { callee, args } => {
                self.mix(17);
                self.hash_expr(ast, *callee);
                self.hash_args(ast, args);
            }
            Expr::Wrap { path, args } => {
                self.mix(18);
                self.hash_path(ast, path);
                self.hash_args(ast, args);
            }
            Expr::DynamicMember { path, member, args } => {
                self.mix(19);
                self.hash_path(ast, path);
                self.hash_expr(ast, *member);
                match args {
                    Some(xs) => {
                        self.mix(1);
                        self.hash_args(ast, xs);
                    }
                    None => self.mix(0),
                }
            }
            Expr::Record {
                name,
                fields,
                spread,
            } => {
                self.mix(20);
                self.hash_opt_path(ast, name.as_ref());
                self.mix(fields.len());
                for f in fields {
                    self.mix_name(&f.name);
                    self.hash_storage(ast, &f.storage);
                    self.hash_opt_expr(ast, f.explicit_value());
                }
                self.hash_opt_expr(ast, *spread);
            }
            Expr::MappedRecord {
                name,
                storage,
                pattern,
                iterable,
                key,
                value,
            } => {
                self.mix(21);
                self.hash_opt_path(ast, name.as_ref());
                self.hash_storage(ast, storage);
                self.hash_pat(ast, *pattern);
                self.hash_expr(ast, *iterable);
                self.hash_expr(ast, *key);
                self.hash_expr(ast, *value);
            }
            Expr::Array(xs) => {
                self.mix(22);
                self.hash_exprs(ast, xs);
            }
            Expr::Tuple(xs) => {
                self.mix(23);
                self.hash_exprs(ast, xs);
            }
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
            } => {
                self.mix(24);
                self.hash_pat(ast, *pattern);
                self.hash_expr(ast, *iterable);
                self.hash_expr(ast, *value);
            }
            Expr::Map(entries) => {
                self.mix(25);
                self.mix(entries.len());
                for (k, v) in entries {
                    self.hash_expr(ast, *k);
                    self.hash_expr(ast, *v);
                }
            }
            Expr::Quote(target) => {
                self.mix(26);
                match target {
                    QuoteTarget::Type(t) => {
                        self.mix(1);
                        self.hash_ty(ast, *t);
                    }
                    QuoteTarget::Effect(p) => {
                        self.mix(2);
                        self.hash_path(ast, p);
                    }
                    QuoteTarget::DynamicMember {
                        is_effect,
                        path,
                        member,
                    } => {
                        self.mix(3);
                        self.mix_bool(*is_effect);
                        self.hash_path(ast, path);
                        self.hash_expr(ast, *member);
                    }
                }
            }
            Expr::Meta(e) => {
                self.mix(27);
                self.hash_expr(ast, *e);
            }
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => {
                self.mix(29);
                self.mix_bool(*is_meta);
                self.hash_condition(ast, condition);
                self.hash_expr(ast, *yes);
                self.hash_opt_expr(ast, *no);
            }
            Expr::Per {
                is_meta,
                source,
                mode,
                pattern,
                state,
                spec,
                body,
                exit,
                ..
            } => {
                self.mix(30);
                self.mix_bool(*is_meta);
                self.hash_expr(ast, *source);
                self.mix_mode(*mode);
                self.hash_pat(ast, *pattern);
                match state {
                    Some(st) => {
                        self.mix(1);
                        self.hash_expr(ast, st.value);
                        self.mix_mode(st.mode);
                        self.hash_pat(ast, st.pattern);
                    }
                    None => self.mix(0),
                }
                self.hash_where_proofs(ast, &spec.invariants);
                self.hash_stmts(ast, &spec.helpers);
                self.hash_expr(ast, *body);
                self.hash_opt_expr(ast, *exit);
            }
            Expr::Loop {
                allow_diverge,
                inits,
                spec,
                body,
                exit,
            } => {
                self.mix(42);
                self.mix_bool(*allow_diverge);
                self.mix(inits.len());
                for init in inits {
                    self.hash_expr(ast, init.value);
                    self.mix_mode(init.mode);
                    self.hash_pat(ast, init.pattern);
                }
                self.hash_where_proofs(ast, &spec.invariants);
                self.hash_stmts(ast, &spec.helpers);
                self.hash_expr(ast, *body);
                self.hash_opt_expr(ast, *exit);
            }
            Expr::RecurJump { args } => {
                self.mix(31);
                self.mix(args.len());
                for a in args {
                    self.mix_opt_name(a.name.as_ref());
                    self.mix_mode(a.mode);
                    self.hash_expr(ast, a.value);
                }
            }
            Expr::Match {
                is_meta,
                mode,
                value,
                arms,
            } => {
                self.mix(32);
                self.mix_bool(*is_meta);
                self.mix_mode(*mode);
                self.hash_expr(ast, *value);
                self.hash_match_arms(ast, arms);
            }
            Expr::GuardMatch { is_meta, arms } => {
                self.mix(33);
                self.mix_bool(*is_meta);
                self.mix(arms.len());
                for arm in arms {
                    match arm {
                        GuardArm::Wildcard(e) => {
                            self.mix(1);
                            self.hash_expr(ast, *e);
                        }
                        GuardArm::Cond { condition, body } => {
                            self.mix(2);
                            self.hash_condition(ast, condition);
                            self.hash_expr(ast, *body);
                        }
                    }
                }
            }
            Expr::Closure {
                params,
                obligations,
                body,
            } => {
                self.mix(34);
                self.hash_params(ast, params);
                self.hash_obligations(ast, obligations);
                self.hash_expr(ast, *body);
            }
            Expr::Accessor(steps) => {
                self.mix(35);
                self.mix(steps.len());
                for (safe, step) in steps {
                    self.mix_bool(*safe);
                    match step {
                        AccessorStep::Member(mem) => {
                            self.mix(0);
                            self.hash_member(ast, mem);
                        }
                        AccessorStep::Raw => self.mix(1),
                    }
                }
            }
            Expr::Transfer { kind, value } => {
                self.mix(36);
                self.mix(match kind {
                    Transfer::Return => 0,
                    Transfer::Leave => 1,
                    Transfer::Onward => 2,
                });
                self.hash_opt_expr(ast, *value);
            }
            Expr::TailJump { target, args } => {
                self.mix(41);
                self.hash_path(ast, target);
                self.hash_args(ast, args);
            }
            Expr::Hole => self.mix(37),
            Expr::ArrayComp {
                mode,
                pattern,
                source,
                body,
                ..
            } => {
                self.mix(38);
                self.mix_mode(*mode);
                self.hash_pat(ast, *pattern);
                self.hash_expr(ast, *source);
                self.hash_expr(ast, *body);
            }
            Expr::MapComp {
                mode,
                pattern,
                source,
                key,
                value,
                ..
            } => {
                self.mix(40);
                self.mix_mode(*mode);
                self.hash_pat(ast, *pattern);
                self.hash_expr(ast, *source);
                self.hash_expr(ast, *key);
                self.hash_expr(ast, *value);
            }
        }
    }

    fn hash_match_arms(&mut self, ast: &Ast, arms: &[MatchArm]) {
        self.mix(arms.len());
        for arm in arms {
            match arm {
                MatchArm::Case {
                    pattern,
                    guard,
                    body,
                } => {
                    self.mix(1);
                    self.hash_pat(ast, *pattern);
                    match guard {
                        Some(c) => {
                            self.mix(1);
                            self.hash_condition(ast, c);
                        }
                        None => self.mix(0),
                    }
                    self.hash_expr(ast, *body);
                }
                MatchArm::Expansion(_) => panic!("surface parser created an internal expansion"),
            }
        }
    }

    fn hash_pat(&mut self, ast: &Ast, id: PatternId) {
        let node = ast.pattern(id);
        self.mix_span(node.span);
        match &node.value {
            Pattern::Wildcard => self.mix(1),
            Pattern::Unit => self.mix(2),
            Pattern::Binding(st, n) => {
                self.mix(3);
                self.hash_storage(ast, st);
                self.mix_name(n);
            }
            Pattern::Literal(l) => {
                self.mix(4);
                self.mix_literal(l);
            }
            Pattern::Or(ps) => {
                self.mix(5);
                self.hash_pats(ast, ps);
            }
            Pattern::Tuple(ps) => {
                self.mix(6);
                self.hash_pats(ast, ps);
            }
            Pattern::Slice { text, elements } => {
                self.mix(7);
                self.mix_bool(*text);
                self.hash_pats(ast, elements);
            }
            Pattern::Rest(n) => {
                self.mix(8);
                self.mix_opt_name(n.as_ref());
            }
            Pattern::Constructor(p, pl) => {
                self.mix(9);
                self.hash_path(ast, p);
                match pl {
                    Some(ps) => {
                        self.mix(1);
                        self.hash_pats(ast, ps);
                    }
                    None => self.mix(0),
                }
            }
            Pattern::DynamicConstructor { path, tag, payload } => {
                self.mix(18);
                self.hash_path(ast, path);
                self.hash_expr(ast, *tag);
                self.hash_opt_pat(ast, *payload);
            }
            Pattern::Wrap(p, ps) => {
                self.mix(10);
                self.hash_path(ast, p);
                self.hash_pats(ast, ps);
            }
            Pattern::Record { fields, rest } => {
                self.mix(11);
                self.mix(fields.len());
                for f in fields {
                    self.mix_name(&f.name);
                    self.hash_storage(ast, &f.storage);
                    self.hash_opt_pat(ast, f.pattern);
                }
                match rest {
                    RecordRest::None => self.mix(0),
                    RecordRest::Ignore => self.mix(1),
                    RecordRest::Bind(n) => {
                        self.mix(2);
                        self.mix_name(n);
                    }
                }
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                self.mix(12);
                self.hash_opt_expr(ast, *start);
                self.hash_opt_expr(ast, *end);
                self.mix_bool(*inclusive);
            }
            Pattern::RangeBind { lo, hi, inclusive } => {
                self.mix(13);
                self.mix_name(lo);
                self.mix_name(hi);
                self.mix_bool(*inclusive);
            }
            Pattern::Subset { ty, binding } => {
                self.mix(14);
                self.hash_ty(ast, *ty);
                self.hash_pat(ast, *binding);
            }
            Pattern::Typed { pattern, ty } => {
                self.mix(15);
                self.hash_pat(ast, *pattern);
                self.hash_ty(ast, *ty);
            }
            Pattern::Type(t) => {
                self.mix(16);
                self.hash_ty(ast, *t);
            }
            Pattern::Macro(call) => {
                self.mix(18);
                self.hash_expr(ast, *call);
            }
            Pattern::TypeBinding(n) => {
                self.mix(17);
                self.mix_name(n);
            }
        }
    }
}

fn hash_ast(ast: &Ast, source: &SourceFile, tokens: &[lexer::Token]) -> String {
    let mut h = AstHasher::new(source, tokens);
    h.hash_stmts(ast, &ast.items);
    h.hash_macro_insertions(ast);
    h.finish()
}

#[derive(Debug, Eq, PartialEq)]
enum Outcome {
    Ok {
        tokens: usize,
        items: usize,
        ast_hash: String,
    },
    EncErr,
    LexErr,
    ParseErr,
}

fn run_rust_frontend(label: &str, bytes: &[u8], kind: Option<FileKind>) -> Outcome {
    let Ok(source) = SourceFile::from_bytes(
        FileId::from_path(Path::new(label)),
        PathBuf::from(label),
        bytes,
    ) else {
        return Outcome::EncErr;
    };
    let lexed = lexer::lex_with_recovery(&source);
    if !lexed.diagnostics.is_empty() {
        return Outcome::LexErr;
    }
    let resolved_kind = kind.unwrap_or_else(|| parser::infer_file_kind(&source, &lexed.tokens));
    match parser::parse(&source, &lexed.tokens, resolved_kind) {
        Ok(ast) => Outcome::Ok {
            tokens: lexed.tokens.len(),
            items: ast.items.len(),
            ast_hash: hash_ast(&ast, &source, &lexed.tokens),
        },
        Err(_) => Outcome::ParseErr,
    }
}

fn run_self_hosted_parity_batch(items: &[(String, Option<FileKind>, Vec<u8>)]) -> Vec<Outcome> {
    let bin = lang_driver::fmt_tool::resolve_fmt_binary().expect("resolve self-hosted compiler");
    let mut payload = Vec::new();
    for (label, kind, bytes) in items {
        let k = kind.map_or("auto", kind_arg);
        let safe_label = label.replace(['\t', '\n', '\r'], " ");
        let _ = writeln!(&mut payload, "{k}\t{safe_label}\t{}", bytes.len());
        payload.extend_from_slice(bytes);
    }
    let mut child = Command::new(&bin)
        .env_remove("RIL_GC_STRESS")
        .arg("parity-check")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn self-hosted compiler parity-check");
    let mut stdin_pipe = child.stdin.take();
    let output = std::thread::scope(|s| {
        let writer = s.spawn(move || {
            if let Some(mut stdin) = stdin_pipe.take() {
                let _ = stdin.write_all(&payload);
            }
        });
        let res = child.wait_with_output();
        let _ = writer.join();
        res
    })
    .expect("wait on self-hosted compiler parity-check");
    assert!(
        output.status.success(),
        "self-hosted parity-check failed:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf-8 parity-check stdout");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines.len(),
        items.len(),
        "parity-check output line count mismatch"
    );
    lines
        .into_iter()
        .map(|line| {
            let parts: Vec<&str> = line.split('\t').collect();
            match parts.first().copied() {
                Some("OK") => Outcome::Ok {
                    tokens: parts.get(1).and_then(|s| s.parse().ok()).unwrap_or(0),
                    items: parts.get(2).and_then(|s| s.parse().ok()).unwrap_or(0),
                    ast_hash: parts.get(3).copied().unwrap_or_default().to_owned(),
                },
                Some("ENC_ERR") => Outcome::EncErr,
                Some("LEX_ERR") => Outcome::LexErr,
                Some("PARSE_ERR") => Outcome::ParseErr,
                other => panic!("unexpected parity-check line `{line}` ({other:?})"),
            }
        })
        .collect()
}

fn language_entries() -> Vec<(String, FileKind, Vec<u8>)> {
    let mut entries = Vec::new();
    for (name, source) in [
        (
            "quote_static_and_host_inputs",
            "quote fn select<T>(value: T, meta enabled: bool, fallback: quote<T>) -> T { if enabled { value } else { quote[fallback] } }\n\
             fn read(n: int) -> int { macro(select(n, true, fallback: quote(n + 1))) }\n\
             fn fetch(n: int) -> int { macro(select<int>(n, false, quote { let x = n; x + 1 })) }",
        ),
        (
            "quote_structural_results",
            "pub meta fn generate(name: str) -> Macro::Variants { quote { quote[Macro::identifier(name)] } }\n\
             meta fn each<Element, Fragment |> Macro::Sequence>(items: []Element, generate: fn(Element) -> Fragment) -> Fragment { quote {} }\n\
             meta fn adjust(value: quote<int>) -> quote<int> { quote { quote[value] + 1 } }\n\
             quote fn map(value: int, meta transform: fn(quote<int>) -> quote<int>) -> int { quote[transform(quote(value))] }",
        ),
        (
            "quote_structural_module_alias",
            "meta fn tags() -> Syntax::Variants { quote { Ready } }\n\
             meta fn fields() -> Macro::RecordFields { quote { value: int } }\n\
             use std/macro as Syntax",
        ),
        (
            "quote_user_sub_shadows_default",
            "meta fn value() -> Macro::Variants { 42 }\n\
             sub Macro { pub type Variants = int }",
        ),
        (
            "quote_user_import_shadows_default",
            "use pkg/records as Macro\n\
             meta fn value() -> Macro::Pattern { 42 }",
        ),
        (
            "quote_imported_member_shadows_default",
            "meta fn value() -> Macro::Variants { 42 }\n\
             use pkg/records::(Generator as Macro)",
        ),
        (
            "quote_ordinary_module_members",
            "use std/macro\n\
             meta fn descriptor() -> Macro::Shape { .{ minimum: 0 } }\n\
             meta fn scalar() -> Other::Variants { 42 }",
        ),
        (
            "quote_module_scope_and_siblings",
            "sub Left {\n\
                 sub Macro { pub type Variants = int }\n\
                 meta fn count() -> Macro::Variants { 0 }\n\
             }\n\
             sub Right {\n\
                 meta fn tags() -> Syntax::Variants { quote { Ready } }\n\
                 use std/macro as Syntax\n\
             }\n\
             meta fn fields() -> Macro::TupleTypes { quote { int, str } }\n\
             meta fn count() -> Syntax::Variants { 1 }",
        ),
        (
            "quote_ignore_nested_declarations",
            "quote fn quote_text() -> str { \"sub Macro\" }\n\
             fn embedded() -> int { macro(example { sub Macro { use std/macro as Syntax } }) }\n\
             meta fn tags() -> Macro::Variants { quote { Ready } }\n\
             meta fn count() -> Syntax::Variants { 1 }",
        ),
        (
            "quote_types_and_declaration_visibility",
            "type Generator = .{ transform: fn(int) -> quote<int>, action: quote<fn(int) -> int> }\n\
             pub macro(publish(quote(1 + 2)))\n\
             pkg macro(publish(quote { 3 }))",
        ),
        (
            "invalid_quote_parameters",
            "quote fn test(meta value: quote<int>) -> int { quote[value] }",
        ),
        (
            "invalid_quote_type_arguments",
            "type Invalid = quote<int, str>",
        ),
        (
            "invalid_quote_delimiter",
            "quote fn test() -> int { quote[fragment) }",
        ),
        (
            "invalid_quoted_access",
            "fn bad(x: int) -> int { macro(test(quote(mut x))) }",
        ),
        (
            "macro_static_contracts",
            "fn check(number: int) -> int where macro(bits { int: {number} and 7 }) == 0 { number }\n\
             type Word<size: int> = [size]U8\n\
             type Wide = Word<{macro(bits { int: 1 shift_left 5 })}>\n\
             type Byte = 0..(macro(bits { int: 1 shift_left 8 }))",
        ),
        (
            "macro_infix_bit_expressions",
            "macro(bits) fn extract(value: int, offset: Nat) -> int { int: (value shift_right offset) and 255 }\n\
             fn mask(value: U8, flag: U8) -> U8 { macro { bits(value) { not value[0..8] xor {flag} } } }",
        ),
        (
            "macro_insertions",
            "type sum State { Idle; macro(enter()); macro(exit()); Done }\n\
             fn name(value: State) -> str { match value { macro(names<State>()) } }\n\
             ffi(c) Input { macro(first()); fn read() @io -> int; macro(last()) }",
        ),
        (
            "macro_insertions_only",
            "type sum State { macro(variants()) }\n\
             ffi(c) Output { macro(declarations()) }\n\
             fn run(n: int) -> int { match n { 0 -> 0; macro(more()); _ -> 1 } }",
        ),
        (
            "macro_record_tuple_and_type_slots",
            "type Message = .{ id: macro(number()), macro(fields()), text: str }\n\
             type Pair = (macro(types()),)\n\
             fn build() -> Message { .{ id: 2, macro(values()), text: \"ok\" } }\n\
             fn pair() -> Pair { (macro(items()),) }",
        ),
        ("invalid_record_splice", "type Invalid = .{ macro[fields] }"),
        (
            "macro_pattern_or_arm",
            "fn test(n: int) -> int { match n { macro(first()) if true -> 1; macro(second()) | 3 -> 2; macro(rest()) } }",
        ),
        (
            "invalid_variant_splice",
            "type sum Unknown { macro[names] }",
        ),
        ("invalid_foreign_template", "ffi(c) Unknown { macro { } }"),
        (
            "macro_block_pipeline",
            r#"type sum State { macro { let names = ["Open", "Closed"]; names |> Macro::each(\name -> quote { quote[Macro::identifier(name)] }) } }"#,
        ),
        (
            "macro_block_tail_and_domain",
            "fn f(n: U8) -> int { macro { bits(n) { n[0..4] } } + macro { let x = 1; quote(x) } }",
        ),
        (
            "macro_block_pattern_or_arm",
            "fn f(n: int) -> int { match n { macro { one() } if true -> 1; macro { two() } | 3 -> 2; macro { rest() } } }",
        ),
        (
            "macro_block_missing_tail",
            "fn f() -> int { macro { let n = 1 } }",
        ),
        (
            "missing_arm_separator",
            "fn f(n: int) -> int { match n { macro(more()) _ -> 1 } }",
        ),
    ] {
        entries.push((
            format!("{name}.ril"),
            FileKind::Module,
            source.as_bytes().to_vec(),
        ));
    }
    for suite in lang_test::discover(&repo_root().join("tests")).expect("discover language suites")
    {
        for case in suite.cases {
            let kind = match case.pkg.unit {
                lang_test::Unit::Bin => FileKind::Executable,
                lang_test::Unit::Lib | lang_test::Unit::Cdylib => FileKind::Module,
                lang_test::Unit::Snippet => FileKind::Snippet,
            };
            if let Some(file) = case.pkg.files.get(&case.pkg.entry) {
                let label = format!("{}-{}.ril", suite.name, case.id);
                entries.push((label, kind, file.bytes.clone()));
            }
        }
    }
    entries
}

#[test]
fn rust_and_self_hosted_frontends_match_across_repo_and_language_suites() {
    let root = repo_root();
    let mut batch: Vec<(String, Option<FileKind>, Vec<u8>)> = Vec::new();

    // 1. All production/test `.ril` files across std/, pkgs/, dev/tools/, dev/benches/, compiler/.
    let dirs: Vec<PathBuf> = ["std", "pkgs", "dev/tools", "dev/benches", "compiler"]
        .into_iter()
        .map(|d| root.join(d))
        .collect();
    let files = lang_driver::collect_ril_files_checked(&dirs, &[]).expect("collect repo ril files");
    assert!(
        files.len() >= 80,
        "expected >= 80 repo .ril files, got {}",
        files.len()
    );
    for file in files {
        let rel = file
            .strip_prefix(&root)
            .unwrap_or(&file)
            .display()
            .to_string();
        let bytes = std::fs::read(&file).expect("read repo ril file");
        batch.push((rel, None, bytes));
    }

    // Include programs whose errors belong to later compiler stages.
    for (label, kind, bytes) in language_entries() {
        batch.push((label, Some(kind), bytes));
    }

    let sh_outcomes = run_self_hosted_parity_batch(&batch);
    let mut mismatches = Vec::new();
    for ((label, kind, bytes), sh) in batch.iter().zip(sh_outcomes) {
        let rust = run_rust_frontend(label, bytes, *kind);
        if rust != sh {
            mismatches.push(format!("  {label}: rust={rust:?} vs self_hosted={sh:?}"));
        }
    }
    assert!(
        mismatches.is_empty(),
        "found {} Rust <-> self-hosted frontend parity mismatch(es):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );
}

fn semantic_hash(src: &SourceFile, kind: FileKind) -> Option<String> {
    let tokens = lexer::lex(src).ok()?;
    let ast = parser::parse(src, &tokens, kind).ok()?;
    let mut hasher = AstHasher::new(src, &tokens);
    hasher.compare_layout = false;
    hasher.hash_stmts(&ast, &ast.items);
    hasher.hash_macro_insertions(&ast);
    Some(hasher.finish())
}

fn assert_format_roundtrip(input: &SourceFile, kind: FileKind, expected: String) {
    let label = input.path().display();
    let formatted = lang_driver::fmt_tool::format_source_worker(input, kind)
        .unwrap_or_else(|diags| panic!("format {label}: {diags:?}"));
    let output = SourceFile::from_bytes(FileId(1), input.path().to_owned(), formatted.as_bytes())
        .expect("formatted source");
    assert_eq!(
        Some(expected),
        semantic_hash(&output, kind),
        "{label}: {} -> {formatted}",
        input.text()
    );
    assert_eq!(
        formatted,
        lang_driver::fmt_tool::format_source_worker(&output, kind)
            .unwrap_or_else(|diags| panic!("reformat {label}: {diags:?}")),
        "{label} did not stabilize"
    );
}

#[test]
fn formatting_preserves_parseable_language_cases() {
    for (label, kind, bytes) in language_entries() {
        // Invalid encoding, lexer and syntax fixtures are covered by the
        // parity test. A type error does not prevent formatting a program.
        if let Ok(input) = SourceFile::from_bytes(FileId(1), label.into(), &bytes)
            && let Some(hash) = semantic_hash(&input, kind)
        {
            assert_format_roundtrip(&input, kind, hash);
        }
    }
}

#[test]
fn formatting_preserves_expression_structure_and_control_flow() {
    for text in [
        "fn neg(x: int) -> int { - -x }",
        "fn cmp(a:int,b:int,c:int,d:int) -> bool { a< b && c> -d }",
        "fn f() -> int { outer((select<A, B>)(x, y)) }",
        "fn f() -> bool { outer((a < b), c > (d)) }",
        "fn f() -> bool { a<b>>1 && a < macro(bits { int: {b} shift_right 1 }) }",
        "fn compare() -> bool { a < b >> 1 }",
        "fn compare() -> bool { a<b>>=1 }",
        "fn read(values: []int, index: Nat) -> int where Len<values>>index { values[index] }",
        "type Flag = Flags<{ x > 0 }, { macro(bits { int: 16 shift_right 1 }) }, { <(x > 0)> }>",
        r"fn f(xs: []int |> All<{ \n: int -> n > 0 }>) -> int { len(xs) }",
        "type Store<n: Nat, cap: Nat = {n + 1}> = [cap]int",
        "fn masks(a: int, b: int, x: ?int) -> ?int { Some(macro(bits { int: {a} xor {-b} xor {^x} })) }",
        "fn flag(v: ?bool) -> ?bool { Some(!^v) }",
        "fn pipe() -> () { buf |> mut ^write(1) }",
        "fn shared() -> () { buf |> ^mut ^share }",
        "fn defer_call() -> () { defer? finalize(stmt) }",
        "fn defer_pipe() -> () { defer? stmt |> finalize }",
        "fn defer_block() -> () { defer? resource { record(1); close(resource) } }",
        "fn calc() -> int { meta([1, 2])[0] + meta((2, 3)).1 }",
        "meta [Tag] fn label() -> str { meta(item.key) }",
        "fn label() -> str { meta(item).key }",
        "fn nav(c: ?Config) -> ?int { Some(c?.port ?? 80) }",
        "fn prop(c: ?Config) -> ?int { Some((^c).port ?? 80) }",
        "fn nominal(c: ?Config) -> ?int { Some((^c)._.port ?? 80) }",
        "fn label(s: str) -> !<str, str> { Ok((s |> ^parse)\n    .name) }",
        "fn tuple(x: ?Pair) -> int { (x?.pair).1 }",
        r"fn run(xs: []int) -> []int { xs |> Array::map \x -> { x + 1 } |> touch }",
        r"fn run(xs: []int) -> []int { xs |> Array::map \x -> x + 1 |> touch }",
    ] {
        let input =
            SourceFile::from_bytes(FileId(1), "pkg/f.ril".into(), text.as_bytes()).expect("source");
        let hash = semantic_hash(&input, FileKind::Module).expect("parse");
        assert_format_roundtrip(&input, FileKind::Module, hash);
    }
}
