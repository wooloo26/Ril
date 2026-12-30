mod complexity;
mod imports;
pub(in crate::passes) mod meta;
mod style;

use lang_source::span::FileId;

use crate::{LintContext, passes::util::SyntaxEnv};

pub fn run(ctx: &mut LintContext<'_>) {
    let file_ids: Vec<FileId> = ctx
        .target_files
        .iter()
        .copied()
        .filter(|id| ctx.syntax_files.contains_key(id))
        .collect();

    for file_id in file_ids {
        let Some(data) = ctx.syntax_files.get(&file_id) else {
            continue;
        };
        let ast = data.ast.clone();
        let tokens = &data.tokens;
        let src = ctx.source_text(file_id);
        let env = SyntaxEnv {
            file_id,
            ast: &ast,
            tokens,
            src,
        };

        imports::check_import_order(ctx, env);
        meta::check_redundant_meta(ctx, env);
        for &item in &ast.items {
            style::walk_stmt(ctx, env, item, true, 0);
        }
    }
}
