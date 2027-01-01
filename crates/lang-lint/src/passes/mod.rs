pub mod access;
pub mod effects;
pub mod hir;
pub mod oo;
pub mod syntax;
pub mod typed;
pub(crate) mod util;

use crate::LintContext;

pub fn run_all(ctx: &mut LintContext<'_>) {
    syntax::run(ctx);
    let semantic_start = ctx.raw_findings.len();
    if ctx.hir.is_some() {
        hir::run(ctx);
    }
    if ctx.typed.is_some() {
        typed::run(ctx);
        effects::run(ctx);
        oo::run(ctx);
    }
    if ctx.typed.is_some() && ctx.analysis.is_some() {
        access::run(ctx);
    }
    ctx.project_semantic_findings(semantic_start);
}
