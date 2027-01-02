#![no_main]

use std::path::PathBuf;

use lang_source::span::{FileId, SourceFile};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let path = PathBuf::from("pkg/fuzz.ril");
    let Ok(source) = SourceFile::from_bytes(FileId::from_path(&path), path, data) else {
        return;
    };
    let lexed = lexer::lex_with_recovery(&source);
    let len = source.text().len();
    for tok in &lexed.tokens {
        assert!(tok.span.start <= tok.span.end && tok.span.end <= len);
    }
    for triv in &lexed.trivia {
        assert!(triv.span.start <= triv.span.end && triv.span.end <= len);
    }
    let _ = parser::parse_with_recovery(&source, &lexed.tokens, FileKind::Module);
});
