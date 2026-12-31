//! Algebraic effects and foreign contracts.

use std::collections::{BTreeSet, HashMap};

use lang_hir::{DefinitionId, DefinitionKind, Resolution};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Expr, ExprId, ForbiddenBehavior, Function, GuardArm, Mode, Path, StmtId, StmtKind, Type,
    Visibility,
};
use lang_ty::TypedProgram;

use crate::{LintContext, passes::util::TypedEnv, registry};

pub fn run(ctx: &mut LintContext<'_>) {
    let Some(typed) = ctx.typed else {
        return;
    };
    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(file) = typed.hir.files().find(|f| f.id == file_id) else {
            continue;
        };
        let ast = file.ast.clone();
        let src = ctx.source_text(file_id);

        let mut ctl_handlers: HashMap<DefinitionId, Vec<ExprId>> = HashMap::new();
        let collect_all_ctl = ctx.may_fire(&registry::UNNECESSARY_CTL_OP)
            || ctx.may_fire(&registry::ACCIDENTAL_STACKFUL_CTL);
        if collect_all_ctl {
            for &item in &ast.items {
                collect_ctl_handlers_stmt(typed, &ast, item, &mut ctl_handlers);
            }
        }

        let env = TypedEnv {
            typed,
            file_id,
            ast: &ast,
            src,
        };
        if ctx.may_fire(&registry::ACCIDENTAL_STACKFUL_CTL) {
            check_accidental_stackful_ctl(ctx, env, &ctl_handlers);
        }
        walk_namespace(ctx, env, &ast.items, true, false, &ctl_handlers);
    }
}

fn walk_namespace(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    items: &[StmtId],
    is_file: bool,
    tagged: bool,
    ctl_handlers: &HashMap<DefinitionId, Vec<ExprId>>,
) {
    // A header shared exclusively by foreign declarations has the same
    // justification as putting the contract on each bodyless function.
    let mut has_ffi = false;
    let only_ffi = items.iter().all(|&id| match env.ast.stmt(id).value.kind {
        StmtKind::ForeignUse { .. } => {
            has_ffi = true;
            true
        }
        StmtKind::Import(_) | StmtKind::ModuleForbids(_) | StmtKind::EffectAlias { .. } => true,
        _ => false,
    }) && has_ffi;
    for &item in items {
        if let StmtKind::ModuleForbids(paths) = &env.ast.stmt(item).value.kind {
            if !only_ffi {
                check_forbid_paths(ctx, env.typed, env.src, paths, is_file);
            }
        } else {
            walk_stmt(ctx, env, item, false, tagged, ctl_handlers);
        }
    }
}

fn walk_stmt(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    stmt_id: StmtId,
    in_effect: bool,
    inherited_tag: bool,
    ctl_handlers: &HashMap<DefinitionId, Vec<ExprId>>,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let spanned = ast.stmt(stmt_id);
    if ctx.is_in_pruned_meta_branch(spanned.span) {
        return;
    }
    match &spanned.value.kind {
        StmtKind::Function(fun) => {
            if !in_effect {
                check_function_effects(
                    ctx,
                    env,
                    spanned.value.visibility,
                    &spanned.value.attrs,
                    fun,
                    inherited_tag,
                );
            }
            for &h in &fun.helpers {
                walk_stmt(ctx, env, h, false, inherited_tag, ctl_handlers);
            }
            if let Some(body) = fun.body {
                walk_expr_for_nested_decls(ctx, env, body, inherited_tag, ctl_handlers);
            }
        }
        StmtKind::Effect { operations, .. } => {
            if spanned.value.visibility == Visibility::Private
                && ctx.may_fire(&registry::UNNECESSARY_CTL_OP)
            {
                for &op_stmt in operations {
                    if let StmtKind::Function(op_fn) = &ast.stmt(op_stmt).value.kind
                        && op_fn.signature.is_ctl
                        && let Some(op_id) = typed.hir.def_by_name_span(op_fn.name.span)
                        && !typed.hir.is_abort_only_ctl_operation(op_id)
                        && let Some(arms) = ctl_handlers.get(&op_id)
                        && !arms.is_empty()
                        && arms
                            .iter()
                            .all(|&arm| typed.hir.tail_resumptive_ctl_k(file_id, arm).is_some())
                    {
                        let ctl_fix = op_fn.signature.ctl_span.map(|ctl_span| {
                            let bytes = src.as_bytes();
                            let mut del_start = ctl_span.start;
                            let mut del_end = ctl_span.end;
                            let mut line_start = del_start;
                            while line_start > 0 && bytes.get(line_start - 1) != Some(&b'\n') {
                                line_start -= 1;
                            }
                            let only_ws_before = bytes
                                .get(line_start..del_start)
                                .is_some_and(|s| s.iter().all(|&b| b == b' ' || b == b'\t'));
                            if only_ws_before {
                                let mut line_end = del_end;
                                while matches!(bytes.get(line_end), Some(b' ' | b'\t')) {
                                    line_end += 1;
                                }
                                if bytes.get(line_end) == Some(&b'\n') {
                                    del_start = line_start;
                                    del_end = line_end + 1;
                                } else {
                                    del_end = line_end;
                                }
                            } else {
                                while del_start > line_start
                                    && matches!(bytes.get(del_start - 1), Some(b' ' | b'\t'))
                                {
                                    del_start -= 1;
                                }
                            }
                            Fix {
                                id: format!("unnecessary_ctl_op:{}:{}", file_id.0, ctl_span.start),
                                title: format!("Remove `@ctl` from `{}`", op_fn.name.value),
                                safety: FixSafety::Assist,
                                kind: FixKind::Lint,
                                is_preferred: false,
                                is_organize_imports: false,
                                edits: vec![TextEdit::new(
                                    Span::new(file_id, del_start, del_end),
                                    "",
                                )],
                                delta: None,
                            }
                        });
                        let builder = ctx
                            .report(
                                &registry::UNNECESSARY_CTL_OP,
                                op_fn.name.span,
                                format!(
                                    "private `@ctl` operation `{}` is strictly tail-resumptive at every handler site",
                                    op_fn.name.value
                                ),
                            )
                            .with_help(
                                "remove `@ctl` to declare this as a direct `fn` operation and avoid fiber capture overhead (and remove `@ctl` from its `with` handlers)",
                            );
                        if let Some(fix) = ctl_fix {
                            let _ = builder.with_fix(fix);
                        }
                    }
                }
            }
            for &op in operations {
                walk_stmt(ctx, env, op, true, inherited_tag, ctl_handlers);
            }
        }
        StmtKind::Sub { items, .. } => {
            let sub_tagged =
                inherited_tag || attrs_have_testing_tag(typed, ast, &spanned.value.attrs);
            walk_namespace(ctx, env, items, false, sub_tagged, ctl_handlers);
        }
        StmtKind::ForeignUse { items, .. } => {
            for &item in items {
                walk_stmt(ctx, env, item, false, inherited_tag, ctl_handlers);
            }
        }
        _ => {}
    }
}

fn walk_expr_for_nested_decls(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    expr_id: ExprId,
    inherited_tag: bool,
    ctl_handlers: &HashMap<DefinitionId, Vec<ExprId>>,
) {
    let TypedEnv { ast, .. } = env;
    match &ast.expr(expr_id).value {
        Expr::Derive { base, body, .. } => {
            walk_expr_for_nested_decls(ctx, env, *base, inherited_tag, ctl_handlers);
            walk_expr_for_nested_decls(ctx, env, *body, inherited_tag, ctl_handlers);
        }
        Expr::Block {
            statements,
            helpers,
        } => {
            for &s in statements.iter().chain(helpers) {
                match &ast.stmt(s).value.kind {
                    StmtKind::Function(_) | StmtKind::Effect { .. } | StmtKind::Sub { .. } => {
                        walk_stmt(ctx, env, s, false, inherited_tag, ctl_handlers);
                    }
                    StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                        walk_expr_for_nested_decls(ctx, env, *e, inherited_tag, ctl_handlers);
                    }
                    StmtKind::Binding(binding) => {
                        let value = &binding.value;
                        let fallback = &binding.fallback;
                        if let Some(v) = value {
                            walk_expr_for_nested_decls(ctx, env, *v, inherited_tag, ctl_handlers);
                        }
                        if let Some(f) = fallback {
                            walk_expr_for_nested_decls(ctx, env, *f, inherited_tag, ctl_handlers);
                        }
                    }
                    StmtKind::With(handlers) => {
                        for h in handlers {
                            walk_expr_for_nested_decls(
                                ctx,
                                env,
                                h.value,
                                inherited_tag,
                                ctl_handlers,
                            );
                        }
                    }
                    StmtKind::WithCall { call, .. } => {
                        walk_expr_for_nested_decls(ctx, env, *call, inherited_tag, ctl_handlers);
                    }
                    _ => {}
                }
            }
        }
        Expr::If { yes, no, .. } => {
            walk_expr_for_nested_decls(ctx, env, *yes, inherited_tag, ctl_handlers);
            if let Some(n) = no {
                walk_expr_for_nested_decls(ctx, env, *n, inherited_tag, ctl_handlers);
            }
        }
        Expr::Match { arms, .. } => {
            for arm in arms {
                arm.for_each_case(&mut |_, _, body| {
                    walk_expr_for_nested_decls(ctx, env, body, inherited_tag, ctl_handlers);
                });
            }
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                let body = match arm {
                    GuardArm::Wildcard(b) | GuardArm::Cond { body: b, .. } => *b,
                };
                walk_expr_for_nested_decls(ctx, env, body, inherited_tag, ctl_handlers);
            }
        }
        Expr::Per { body, exit, .. } | Expr::Loop { body, exit, .. } => {
            walk_expr_for_nested_decls(ctx, env, *body, inherited_tag, ctl_handlers);
            if let Some(e) = exit {
                walk_expr_for_nested_decls(ctx, env, *e, inherited_tag, ctl_handlers);
            }
        }
        Expr::Closure { body, .. } => {
            walk_expr_for_nested_decls(ctx, env, *body, inherited_tag, ctl_handlers);
        }
        _ => {}
    }
}

fn expand_forbid_path_behaviors(
    typed: &TypedProgram,
    path: &Path,
    visited: &mut BTreeSet<DefinitionId>,
    out: &mut BTreeSet<ForbiddenBehavior>,
) {
    if let [seg] = path.segments.as_slice()
        && seg.arguments.is_empty()
    {
        if seg.name.value == "all" {
            out.extend([
                ForbiddenBehavior::Gc,
                ForbiddenBehavior::Alloc,
                ForbiddenBehavior::Ctl,
                ForbiddenBehavior::Block,
                ForbiddenBehavior::Panic,
                ForbiddenBehavior::Abort,
                ForbiddenBehavior::Diverge,
            ]);
            return;
        }
        if let Some(b) = ForbiddenBehavior::from_name(&seg.name.value) {
            out.insert(b);
            return;
        }
    }
    if let Some(id) = typed
        .hir
        .resolve(path.span)
        .and_then(Resolution::definition)
    {
        let def = typed.hir.definition(id);
        if def.kind == DefinitionKind::EffectAlias
            && visited.insert(id)
            && let Some(stmt) = def.stmt
            && let StmtKind::EffectAlias { items, .. } =
                &typed.hir.file(def.name.span.file).ast.stmt(stmt).value.kind
        {
            for item in items {
                expand_forbid_path_behaviors(typed, item, visited, out);
            }
            visited.remove(&id);
        }
    }
}

fn check_foreign_contract(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    id: DefinitionId,
    fun: &Function,
) {
    let Some(call) = typed.callables.get(&id) else {
        return;
    };
    let assumed: Vec<_> = [ForbiddenBehavior::Abort, ForbiddenBehavior::Diverge]
        .into_iter()
        .filter(|&b| call.forbids_behavior(b))
        .collect();
    if assumed.is_empty() {
        return;
    }

    let def = typed.hir.definition(id);
    let ast = &typed.hir.file(def.name.span.file).ast;
    let mut paths: Vec<_> = fun.signature.obligations.forbids.iter().collect();
    let mut add_headers = |items: &[StmtId]| {
        for &item in items {
            if let StmtKind::ModuleForbids(forbids) = &ast.stmt(item).value.kind {
                paths.extend(forbids);
            }
        }
    };
    add_headers(&ast.items);
    for (_, _, stmt) in typed.hir.enclosing_sub_stmts(def.scope) {
        if let StmtKind::Sub { items, .. } = &ast.stmt(stmt).value.kind {
            add_headers(items);
        }
    }

    let names = assumed
        .iter()
        .map(|b| b.as_str())
        .collect::<Vec<_>>()
        .join(", ");
    let mut report = ctx.report(
        &registry::UNVERIFIED_FFI_CONTRACT,
        fun.name.span,
        format!("foreign function `{}` assumes `@no({names})` without a checkable body", fun.name.value),
    ).with_help("remove the unverified exclusions or document why the host implementation guarantees them");
    for path in paths {
        let mut behaviors = BTreeSet::new();
        expand_forbid_path_behaviors(typed, path, &mut BTreeSet::new(), &mut behaviors);
        if assumed.iter().any(|b| behaviors.contains(b)) {
            report = report.with_label(path.span, "foreign assumption declared here");
        }
    }
}

fn check_forbid_paths(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    src: &str,
    paths: &[Path],
    is_module_forbid: bool,
) {
    let check_implicit = ctx.may_fire(&registry::EXPLICIT_FORBID_IMPLICIT_BEHAVIOR);
    let check_alloc_gc = ctx.may_fire(&registry::EXPLICIT_FORBID_ALLOC_GC);
    if !check_implicit && !check_alloc_gc {
        return;
    }
    let mut implicit_span: Option<Span> = None;
    let mut implicit_names: BTreeSet<&'static str> = BTreeSet::new();
    let mut alloc_gc_span: Option<Span> = None;
    let mut alloc_gc_names: BTreeSet<&'static str> = BTreeSet::new();

    for path in paths {
        let mut visited = BTreeSet::new();
        let mut expanded = BTreeSet::new();
        expand_forbid_path_behaviors(typed, path, &mut visited, &mut expanded);
        for b in expanded {
            match b {
                ForbiddenBehavior::Panic
                | ForbiddenBehavior::Abort
                | ForbiddenBehavior::Diverge => {
                    implicit_span.get_or_insert(path.span);
                    implicit_names.insert(b.as_str());
                }
                ForbiddenBehavior::Gc | ForbiddenBehavior::Alloc => {
                    alloc_gc_span.get_or_insert(path.span);
                    alloc_gc_names.insert(b.as_str());
                }
                ForbiddenBehavior::Ctl | ForbiddenBehavior::Block => {}
            }
        }
    }

    let kind_label = "`@no(...)`";
    let directive_prefix = if is_module_forbid {
        "--! lint: allow"
    } else {
        "-- lint: allow"
    };

    if check_implicit && let Some(span) = implicit_span {
        let text = src.get(span.start..span.end).unwrap_or("...");
        let list: Vec<&str> = implicit_names.into_iter().collect();
        ctx.report(
            &registry::EXPLICIT_FORBID_IMPLICIT_BEHAVIOR,
            span,
            format!(
                "explicit {kind_label} forbidding implicit behavior (`{}`) via `{text}` requires justification",
                list.join("`, `")
            ),
        )
        .with_help(format!(
            "implicit behaviors (`panic`, `abort`, `diverge`) are inferred automatically; remove them or justify with `{directive_prefix}(explicit_forbid_implicit_behavior) -- <reason>`"
        ));
    }

    if check_alloc_gc && let Some(span) = alloc_gc_span {
        let text = src.get(span.start..span.end).unwrap_or("...");
        let list: Vec<&str> = alloc_gc_names.into_iter().collect();
        ctx.report(
            &registry::EXPLICIT_FORBID_ALLOC_GC,
            span,
            format!(
                "explicit {kind_label} forbidding `{}` via `{text}` requires justification",
                list.join("`, `")
            ),
        )
        .with_help(format!(
            "justify with `{directive_prefix}(explicit_forbid_alloc_gc) -- <reason>` (or configure package-wide `no = [\"gc\"]` in `ril.toml`)"
        ));
    }
}

fn check_function_effects(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    visibility: Visibility,
    attrs: &[ExprId],
    fun: &Function,
    inherited_tag: bool,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let fn_def = typed.hir.def_by_name_span(fun.name.span);
    let fn_callable = fn_def.and_then(|id| typed.callables.get(&id));
    let effects: &[String] = fn_callable.map_or(&[], |c| c.effects.as_slice());

    // 0a. explicit_implicit_behavior (default Deny): reject explicit @gc/@panic/@abort/@diverge
    // (or aliases expanding to them) on named functions unless explicitly allowed.
    // When `explicit_alloc_gc` is active, `@gc` / `@alloc` on named functions are mandated and exempt.
    if ctx.may_fire(&registry::EXPLICIT_IMPLICIT_BEHAVIOR)
        && let Some(call) = fn_callable
        && !call.explicit_behaviors.is_empty()
    {
        let exempt_alloc_gc = ctx.may_fire(&registry::EXPLICIT_ALLOC_GC);
        let names: Vec<&str> = call
            .explicit_behaviors
            .iter()
            .filter(|b| {
                !(exempt_alloc_gc && matches!(b, ForbiddenBehavior::Gc | ForbiddenBehavior::Alloc))
            })
            .map(|b| b.as_str())
            .collect();
        if !names.is_empty() {
            let report_span = fun
                .signature
                .obligations
                .effects
                .first()
                .map_or(fun.name.span, |p| p.span);
            ctx.report(
                &registry::EXPLICIT_IMPLICIT_BEHAVIOR,
                report_span,
                format!(
                    "explicit implicit behavior annotation (`@{}`) is discouraged by default",
                    names.join("`, `@")
                ),
            )
            .with_help(
                "implicit behaviors (`gc`, `alloc`, `panic`, `abort`, `diverge`) are inferred automatically; remove the annotation or opt in with `-- lint: allow(explicit_implicit_behavior)`",
            );
        }
    }

    let is_decl_fn = fn_def.is_some_and(|id| typed.hir.is_decl_fn(id));
    if is_decl_fn
        && ctx.may_fire(&registry::UNVERIFIED_FFI_CONTRACT)
        && let Some(id) = fn_def
    {
        check_foreign_contract(ctx, typed, id, fun);
    }

    // 0a'. explicit_forbid_implicit_behavior & explicit_forbid_alloc_gc: require explicit
    // `-- lint: allow(...) -- <reason>` justification on outer named-fn `@no(...)` (exempting
    // `decl` foreign signatures and callback parameter types).
    if !is_decl_fn && !fun.signature.obligations.forbids.is_empty() {
        check_forbid_paths(ctx, typed, src, &fun.signature.obligations.forbids, false);
    }

    // 0b. redundant_forbid_effect (default Warn): closed-world function writing `@no(io)` / `@no(UserEff)`
    // directly when it has no open-effect callback param and no `<@E>` param.
    // (`decl` functions require `@no(io)` explicitly to opt out of `@io`, so `@no(io)` is never redundant there.)
    if ctx.may_fire(&registry::REDUNDANT_FORBID_EFFECT)
        && !fun.signature.obligations.forbids.is_empty()
        && let Some(call) = fn_callable
        && !call.has_open_effect_param()
        && call.effect_vars.is_empty()
    {
        for forbid_path in &fun.signature.obligations.forbids {
            let single_seg = match forbid_path.segments.as_slice() {
                [seg] if seg.arguments.is_empty() => Some(seg.name.value.as_str()),
                _ => None,
            };
            let is_single_all = single_seg == Some("all");
            let is_single_behavior = single_seg
                .is_some_and(|n| lang_syntax::syntax::ForbiddenBehavior::from_name(n).is_some());
            if is_single_all || is_single_behavior {
                continue;
            }
            let is_io = single_seg == Some("io") && !is_decl_fn;
            let is_user_eff = typed
                .hir
                .resolve(forbid_path.span)
                .and_then(Resolution::definition)
                .is_some_and(|d| {
                    matches!(
                        typed.hir.definition(d).kind,
                        lang_hir::DefinitionKind::Effect(_)
                    )
                });
            if is_io || is_user_eff {
                let text = src
                    .get(forbid_path.span.start..forbid_path.span.end)
                    .unwrap_or("effect");
                ctx.report(
                    &registry::REDUNDANT_FORBID_EFFECT,
                    forbid_path.span,
                    format!(
                        "redundant `@no({text})` on closed-world function (undeclared effects are already forbidden)"
                    ),
                )
                .with_help(
                    "remove it or use `@no(...)` on an open-effect callback, `<@E>` parameter, or enclosing `sub`",
                );
            }
        }
    }

    let has_ambient_io = effects.iter().any(|e| e == "io");
    let has_stdlib_capability = effects.iter().any(|e| {
        e != "io"
            && typed.effect_definition(e).is_some_and(|def_id| {
                typed
                    .hir
                    .is_stdlib_file(typed.hir.definition(def_id).name.span.file)
            })
    });
    let is_host_bridge = fun.name.value == "main"
        || fun.name.value == "host"
        || fun.name.value.ends_with("_host")
        || fun.name.value.starts_with("host_");

    // 1. mixed_ambient_io_and_capability (default Warn)
    // Exempt bodyless runtime stubs (`fun.body.is_none()`), which bridge host OS primitives.
    if has_ambient_io
        && has_stdlib_capability
        && !is_host_bridge
        && fun.body.is_some()
        && ctx.may_fire(&registry::MIXED_AMBIENT_IO_AND_CAPABILITY)
    {
        ctx.report(
            &registry::MIXED_AMBIENT_IO_AND_CAPABILITY,
            fun.name.span,
            format!(
                "function `{}` mixes ambient `@io` with stdlib capability effects",
                fun.name.value
            ),
        )
        .with_help(
            "either declare only capability effects or bridge them inside this `@io` boundary with `with ...::host`",
        );
    }

    // 2. io_in_untagged_test (default Warn)
    if has_ambient_io
        && ctx.may_fire(&registry::IO_IN_UNTAGGED_TEST)
        && attrs_have_test_attr(typed, ast, attrs)
        && !inherited_tag
        && !attrs_have_testing_tag(typed, ast, attrs)
    {
        ctx.report(
            &registry::IO_IN_UNTAGGED_TEST,
            fun.name.span,
            format!(
                "test `{}` declares `@io` without a `Test::tag(...)` attribute",
                fun.name.value
            ),
        )
        .with_help(
            "prefer pure capability mocks (`Io::captured`, `Fs::memory`, `Env::fake`) or tag real I/O tests with `meta[Test::Case, Test::tag(\"...\")]`",
        );
    }

    // 3. missing_open_effect_on_callback (default Warn)
    if visibility == Visibility::Public && ctx.may_fire(&registry::MISSING_OPEN_EFFECT_ON_CALLBACK)
    {
        for param in &fun.signature.params {
            if let Some(ty_id) = param.ty
                && let Type::Callable(cb_sig) = &ast.ty(ty_id).value
                && (param.mode == Mode::Via || cb_sig.obligations.open_state)
                && !cb_sig.obligations.open_effects
                && cb_sig.obligations.effects.is_empty()
            {
                let param_name = param.name.as_ref().map_or("_", |n| n.value.as_str());
                let param_span = param
                    .name
                    .as_ref()
                    .map_or_else(|| ast.ty(ty_id).span, |n| n.span);
                let ty_span = ast.ty(ty_id).span;
                let has_open_state = cb_sig.obligations.open_state;
                let open_eff_fix = if has_open_state && param.mode == Mode::Via {
                    // `via f: fn(...) @& -> ...` would be rejected by E0550; avoid emitting invalid code.
                    None
                } else {
                    src.get(ty_span.start..ty_span.end)
                        .and_then(|ty_txt| {
                            if has_open_state {
                                ty_txt.find("&..").map(|off| {
                                    (
                                        Span::new(
                                            file_id,
                                            ty_span.start + off,
                                            ty_span.start + off + 3,
                                        ),
                                        "@&",
                                        "Replace `&..` with `@&` on callback type",
                                    )
                                })
                            } else {
                                ty_txt.find("->").map(|off| {
                                    (
                                        Span::new(
                                            file_id,
                                            ty_span.start + off,
                                            ty_span.start + off,
                                        ),
                                        "@.. ",
                                        "Add open effect `@..` to callback type",
                                    )
                                })
                            }
                        })
                        .map(|(edit_span, repl, title)| Fix {
                            id: format!(
                                "missing_open_effect_on_callback:{}:{}",
                                file_id.0, edit_span.start
                            ),
                            title: title.to_owned(),
                            safety: FixSafety::Assist,
                            kind: FixKind::Lint,
                            is_preferred: false,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(edit_span, repl)],
                            delta: None,
                        })
                };
                let builder = ctx
                    .report(
                        &registry::MISSING_OPEN_EFFECT_ON_CALLBACK,
                        param_span,
                        format!(
                            "public callback parameter `{param_name}` omits `@..` / `@&` or an effect parameter"
                        ),
                    )
                    .with_help(
                        "add `@..` (or `@&` when also open on state, or `@.. @no(ctl)` for direct-only callbacks) so callers can pass effectful closures",
                    );
                if let Some(fix) = open_eff_fix {
                    let _ = builder.with_fix(fix);
                }
            }
        }
    }

    // 4. ambient_io_in_pub_fn (opt-in Allow)
    if visibility == Visibility::Public
        && has_ambient_io
        && !is_host_bridge
        && ctx.may_fire(&registry::AMBIENT_IO_IN_PUB_FN)
    {
        ctx.report(
            &registry::AMBIENT_IO_IN_PUB_FN,
            fun.name.span,
            format!(
                "public function `{}` declares ambient `@io`",
                fun.name.value
            ),
        )
        .with_help(
            "prefer capability effects (`@Io::Console`, `@Fs::Read`, `@Env::Environment`, etc.) so callers can mock and compose without host `@io`",
        );
    }

    // 5. mixed_io_and_computation (opt-in Allow)
    if has_ambient_io
        && fun.name.value != "main"
        && let Some(body) = fun.body
        && ctx.may_fire(&registry::MIXED_IO_AND_COMPUTATION)
    {
        let body_span = ast.expr(body).span;
        let line_count = src
            .get(body_span.start..body_span.end)
            .map_or(0, |s| s.lines().count());
        let mut has_recur = false;
        let mut branches = 0usize;
        count_computation_nodes(ast, body, &mut has_recur, &mut branches);
        if line_count >= 20 && (has_recur || branches >= 3) {
            ctx.report(
                &registry::MIXED_IO_AND_COMPUTATION,
                fun.name.span,
                format!(
                    "`@io` function `{}` mixes host I/O with substantial computation ({line_count} lines)",
                    fun.name.value
                ),
            )
            .with_help("extract the core computation into a pure or capability-polymorphic helper");
        }
    }

    // 6. too_many_effects (opt-in Allow)
    let eff_count = fun.signature.obligations.effects.len();
    if eff_count > ctx.config.options.max_effects && ctx.may_fire(&registry::TOO_MANY_EFFECTS) {
        ctx.report(
            &registry::TOO_MANY_EFFECTS,
            fun.name.span,
            format!(
                "function `{}` declares {eff_count} effects (maximum {})",
                fun.name.value, ctx.config.options.max_effects
            ),
        )
        .with_help(
            "bundle related capabilities into a composite `eff` spread (e.g. `Os::Host`) or split responsibilities",
        );
    }

    // 7. pub_unhandled_ctl_effect (opt-in Allow)
    if visibility == Visibility::Public && ctx.may_fire(&registry::PUB_UNHANDLED_CTL_EFFECT) {
        for eff in effects {
            if typed.effect_has_ctl(eff) {
                let short = eff.rsplit("::").next().unwrap_or(eff);
                ctx.report(
                    &registry::PUB_UNHANDLED_CTL_EFFECT,
                    fun.name.span,
                    format!(
                        "public function `{}` exposes unhandled `ctl` effect `@{short}`",
                        fun.name.value
                    ),
                )
                .with_help(
                    "handle `ctl` effects internally or confirm callers expect non-local control transfer",
                );
                break;
            }
        }
    }

    let _ = file_id;
}

fn attrs_have_test_attr(typed: &TypedProgram, ast: &Ast, attrs: &[ExprId]) -> bool {
    attrs.iter().any(|&attr_id| {
        let Expr::Path(path) = &ast.expr(attr_id).value else {
            return false;
        };
        let Some(Resolution::Definition(def_id)) = typed.hir.resolve(path.span) else {
            return false;
        };
        let def = typed.hir.definition(def_id);
        def.name.value == "Case" && typed.hir.is_testing_stdlib_file(def.name.span.file)
    })
}

fn attrs_have_testing_tag(typed: &TypedProgram, ast: &Ast, attrs: &[ExprId]) -> bool {
    attrs.iter().any(|&attr_id| {
        let Expr::Call { callee, .. } = &ast.expr(attr_id).value else {
            return false;
        };
        let Expr::Path(path) = &ast.expr(*callee).value else {
            return false;
        };
        let Some(Resolution::Definition(def_id)) = typed.hir.resolve(path.span) else {
            return false;
        };
        let def = typed.hir.definition(def_id);
        def.name.value == "tag" && typed.hir.is_testing_stdlib_file(def.name.span.file)
    })
}

fn count_computation_nodes(ast: &Ast, expr_id: ExprId, has_recur: &mut bool, branches: &mut usize) {
    match &ast.expr(expr_id).value {
        Expr::Per { body, exit, .. } | Expr::Loop { body, exit, .. } => {
            *has_recur = true;
            count_computation_nodes(ast, *body, has_recur, branches);
            if let Some(e) = exit {
                count_computation_nodes(ast, *e, has_recur, branches);
            }
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            *branches += 1;
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        count_computation_nodes(ast, *e, has_recur, branches);
                    }
                }
            }
            count_computation_nodes(ast, *yes, has_recur, branches);
            if let Some(n) = no {
                count_computation_nodes(ast, *n, has_recur, branches);
            }
        }
        Expr::Match { value, arms, .. } => {
            *branches += 1;
            count_computation_nodes(ast, *value, has_recur, branches);
            for arm in arms {
                arm.for_each_case(&mut |_, _, body| {
                    count_computation_nodes(ast, body, has_recur, branches);
                });
            }
        }
        Expr::GuardMatch { arms, .. } => {
            *branches += 1;
            for arm in arms {
                match arm {
                    GuardArm::Wildcard(b) => count_computation_nodes(ast, *b, has_recur, branches),
                    GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(e)
                                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                    count_computation_nodes(ast, *e, has_recur, branches);
                                }
                            }
                        }
                        count_computation_nodes(ast, *body, has_recur, branches);
                    }
                }
            }
        }
        Expr::Derive { base, body, .. } => {
            count_computation_nodes(ast, *base, has_recur, branches);
            count_computation_nodes(ast, *body, has_recur, branches);
        }
        Expr::Block { statements, .. } => {
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                        count_computation_nodes(ast, *e, has_recur, branches);
                    }
                    StmtKind::Binding(binding) => {
                        if let Some(v) = binding.value {
                            count_computation_nodes(ast, v, has_recur, branches);
                        }
                        if let Some(f) = binding.fallback {
                            count_computation_nodes(ast, f, has_recur, branches);
                        }
                    }
                    StmtKind::With(handlers) => {
                        for h in handlers {
                            count_computation_nodes(ast, h.value, has_recur, branches);
                        }
                    }
                    StmtKind::WithCall { call, .. } => {
                        count_computation_nodes(ast, *call, has_recur, branches);
                    }
                    _ => {}
                }
            }
        }
        Expr::Closure { body, .. } => count_computation_nodes(ast, *body, has_recur, branches),
        Expr::Call { callee, args } => {
            count_computation_nodes(ast, *callee, has_recur, branches);
            for a in args {
                count_computation_nodes(ast, a.value, has_recur, branches);
            }
        }
        _ => {}
    }
}

fn collect_ctl_handlers_stmt(
    typed: &TypedProgram,
    ast: &Ast,
    stmt_id: StmtId,
    out: &mut HashMap<DefinitionId, Vec<ExprId>>,
) {
    match &ast.stmt(stmt_id).value.kind {
        StmtKind::Function(fun) => {
            for &h in &fun.helpers {
                collect_ctl_handlers_stmt(typed, ast, h, out);
            }
            if let Some(body) = fun.body {
                collect_ctl_handlers_expr(typed, ast, body, out);
            }
        }
        StmtKind::Sub { items, .. } => {
            for &item in items {
                collect_ctl_handlers_stmt(typed, ast, item, out);
            }
        }
        StmtKind::With(handlers) => {
            for h in handlers {
                if h.is_ctl
                    && let Some(Resolution::Definition(op_id)) = typed.hir.resolve(h.operation.span)
                {
                    out.entry(op_id).or_default().push(h.value);
                }
                collect_ctl_handlers_expr(typed, ast, h.value, out);
            }
        }
        StmtKind::WithCall { call, .. } => collect_ctl_handlers_expr(typed, ast, *call, out),
        StmtKind::Binding(binding) => {
            if let Some(v) = binding.value {
                collect_ctl_handlers_expr(typed, ast, v, out);
            }
            if let Some(f) = binding.fallback {
                collect_ctl_handlers_expr(typed, ast, f, out);
            }
        }
        StmtKind::Defer { body: e, .. } | StmtKind::Expr(e) => {
            collect_ctl_handlers_expr(typed, ast, *e, out);
        }
        _ => {}
    }
}

fn collect_ctl_handlers_expr(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    out: &mut HashMap<DefinitionId, Vec<ExprId>>,
) {
    match &ast.expr(expr_id).value {
        Expr::Derive { base, body, .. } => {
            collect_ctl_handlers_expr(typed, ast, *base, out);
            collect_ctl_handlers_expr(typed, ast, *body, out);
        }
        Expr::Block {
            statements,
            helpers,
        } => {
            for &s in statements.iter().chain(helpers) {
                collect_ctl_handlers_stmt(typed, ast, s, out);
            }
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        collect_ctl_handlers_expr(typed, ast, *e, out);
                    }
                }
            }
            collect_ctl_handlers_expr(typed, ast, *yes, out);
            if let Some(n) = no {
                collect_ctl_handlers_expr(typed, ast, *n, out);
            }
        }
        Expr::Match { value, arms, .. } => {
            collect_ctl_handlers_expr(typed, ast, *value, out);
            for arm in arms {
                arm.for_each_expr(&mut |e| collect_ctl_handlers_expr(typed, ast, e, out));
            }
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                match arm {
                    GuardArm::Wildcard(b) => collect_ctl_handlers_expr(typed, ast, *b, out),
                    GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(e)
                                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                    collect_ctl_handlers_expr(typed, ast, *e, out);
                                }
                            }
                        }
                        collect_ctl_handlers_expr(typed, ast, *body, out);
                    }
                }
            }
        }
        Expr::Per {
            source,
            state,
            body,
            exit,
            ..
        } => {
            collect_ctl_handlers_expr(typed, ast, *source, out);
            if let Some(st) = state {
                collect_ctl_handlers_expr(typed, ast, st.value, out);
            }
            collect_ctl_handlers_expr(typed, ast, *body, out);
            if let Some(e) = exit {
                collect_ctl_handlers_expr(typed, ast, *e, out);
            }
        }
        Expr::Loop {
            inits, body, exit, ..
        } => {
            for init in inits {
                collect_ctl_handlers_expr(typed, ast, init.value, out);
            }
            collect_ctl_handlers_expr(typed, ast, *body, out);
            if let Some(e) = exit {
                collect_ctl_handlers_expr(typed, ast, *e, out);
            }
        }
        Expr::Closure { body, .. } => collect_ctl_handlers_expr(typed, ast, *body, out),
        Expr::Call { callee, args } => {
            collect_ctl_handlers_expr(typed, ast, *callee, out);
            for a in args {
                collect_ctl_handlers_expr(typed, ast, a.value, out);
            }
        }
        Expr::Pipeline { value, target, .. } => {
            collect_ctl_handlers_expr(typed, ast, *value, out);
            collect_ctl_handlers_expr(typed, ast, *target, out);
        }
        Expr::Binary { left, right, .. } => {
            collect_ctl_handlers_expr(typed, ast, *left, out);
            collect_ctl_handlers_expr(typed, ast, *right, out);
        }
        Expr::In { value, target, .. } => {
            collect_ctl_handlers_expr(typed, ast, *value, out);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        collect_ctl_handlers_expr(typed, ast, b, out);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    collect_ctl_handlers_expr(typed, ast, *t, out);
                }
            }
        }
        Expr::Unary { value, .. }
        | Expr::Cast { value, .. }
        | Expr::Raw { base: value, .. }
        | Expr::Meta(value)
        | Expr::Member { base: value, .. } => collect_ctl_handlers_expr(typed, ast, *value, out),
        Expr::Index { base, index, .. } => {
            collect_ctl_handlers_expr(typed, ast, *base, out);
            collect_ctl_handlers_expr(typed, ast, *index, out);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &it in items {
                collect_ctl_handlers_expr(typed, ast, it, out);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.explicit_value() {
                    collect_ctl_handlers_expr(typed, ast, v, out);
                }
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_ctl_handlers_expr(typed, ast, *k, out);
                collect_ctl_handlers_expr(typed, ast, *v, out);
            }
        }
        Expr::ArrayComp { source, body, .. } => {
            collect_ctl_handlers_expr(typed, ast, *source, out);
            collect_ctl_handlers_expr(typed, ast, *body, out);
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            collect_ctl_handlers_expr(typed, ast, *source, out);
            collect_ctl_handlers_expr(typed, ast, *key, out);
            collect_ctl_handlers_expr(typed, ast, *value, out);
        }
        Expr::Transfer { value: Some(v), .. } => collect_ctl_handlers_expr(typed, ast, *v, out),
        Expr::TailJump { args, .. } => {
            for a in args {
                collect_ctl_handlers_expr(typed, ast, a.value, out);
            }
        }
        _ => {}
    }
}

fn check_accidental_stackful_ctl(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    ctl_handlers: &HashMap<DefinitionId, Vec<ExprId>>,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        ..
    } = env;
    let mut entries: Vec<(DefinitionId, ExprId)> = ctl_handlers
        .iter()
        .flat_map(|(&op_id, arms)| arms.iter().map(move |&arm| (op_id, arm)))
        .collect();
    entries.sort_by_key(|&(_, arm)| ast.expr(arm).span.start);
    for (op_id, arm_expr) in entries {
        if typed.hir.is_abort_only_ctl_operation(op_id) {
            continue;
        }
        let arm_span = ast.expr(arm_expr).span;
        if ctx.is_in_pruned_meta_branch(arm_span) {
            continue;
        }
        let op_name = &typed.hir.definition(op_id).name.value;
        for (resume_span, reason) in
            typed
                .hir
                .find_accidental_stackful_ctl_resumes(file_id, arm_expr, &typed.defer_targets)
        {
            let detail = match reason {
                lang_hir::StackfulCtlReason::NonTailResume => {
                    "in a non-tail position (extra work remains after resumption)"
                }
                lang_hir::StackfulCtlReason::PostResumeDefer => {
                    "behind an unguarded `defer` (cleanup must run after resumption)"
                }
                lang_hir::StackfulCtlReason::InnerWithHandler => {
                    "behind an inner `with` handler (handler frame must stay active across resumption)"
                }
            };
            ctx.report(
                &registry::ACCIDENTAL_STACKFUL_CTL,
                resume_span,
                format!(
                    "`@ctl` handler for `{op_name}` calls `Ctl::resume` {detail}, forcing stackful fiber capture"
                ),
            )
            .with_help(
                "move `Ctl::resume` into strict tail position (with no preceding unguarded `defer` or `with`), or justify stackful capture with `-- lint: allow(accidental_stackful_ctl) -- <reason>`",
            );
        }
    }
}
