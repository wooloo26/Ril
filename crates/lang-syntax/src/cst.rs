//! Lossless concrete syntax token stream (`CstFile`) preserving every source byte,
//! including whitespace and line comments, for `ril fmt` and IDE refactoring.

use lang_source::{
    diag::Diagnostic,
    span::{SourceFile, Span},
};

use crate::lexer::{self, Kind, Token, Trivia};

/// A single concrete element in source order: either a semantic [`Token`] or [`Trivia`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CstElement {
    Token(Token),
    Trivia(Trivia),
}

impl CstElement {
    pub const fn span(self) -> Span {
        match self {
            Self::Token(token) => token.span,
            Self::Trivia(trivia) => trivia.span,
        }
    }

    pub fn text(self, source: &SourceFile) -> &str {
        let span = self.span();
        source.text().get(span.start..span.end).unwrap_or_default()
    }
}

/// Lossless concrete syntax representation of a Ril source file.
#[derive(Clone, Debug)]
pub struct CstFile {
    pub elements: Vec<CstElement>,
    pub diagnostics: Vec<Diagnostic>,
}

impl CstFile {
    /// Lexes `source` with full error recovery and merges semantic tokens with all
    /// trivia into a single byte-exact ordered stream.
    pub fn lex(source: &SourceFile) -> Self {
        let lexed = lexer::lex_with_recovery(source);
        let mut elements = Vec::with_capacity(lexed.tokens.len() + lexed.trivia.len());
        let mut t_idx = 0usize;
        let mut tr_idx = 0usize;
        let mut cursor = 0usize;

        while t_idx < lexed.tokens.len() || tr_idx < lexed.trivia.len() {
            let next_tok = lexed.tokens.get(t_idx).copied();
            let next_triv = lexed.trivia.get(tr_idx).copied();

            let take_trivia = match (next_tok, next_triv) {
                (Some(tok), Some(triv)) => {
                    if tok.kind == Kind::Eof {
                        true
                    } else {
                        triv.span.start < tok.span.start
                    }
                }
                (None, Some(_)) => true,
                (Some(_), None) | (None, None) => false,
            };

            if take_trivia {
                if let Some(triv) = next_triv {
                    if triv.span.start >= cursor && triv.span.end > triv.span.start {
                        elements.push(CstElement::Trivia(triv));
                        cursor = triv.span.end;
                    }
                    tr_idx += 1;
                }
            } else if let Some(tok) = next_tok {
                if tok.kind == Kind::Eof {
                    elements.push(CstElement::Token(tok));
                    t_idx += 1;
                } else {
                    if tok.span.start >= cursor && tok.span.end >= tok.span.start {
                        elements.push(CstElement::Token(tok));
                        cursor = tok.span.end;
                    }
                    t_idx += 1;
                }
            }
        }

        Self {
            elements,
            diagnostics: lexed.diagnostics,
        }
    }

    /// Reconstructs the exact source text from the concrete syntax stream.
    ///
    /// For any lexically valid Ril file, `CstFile::lex(&src).reconstruct(&src) == src.text()`.
    pub fn reconstruct(&self, source: &SourceFile) -> String {
        let mut out = String::with_capacity(source.text().len());
        let mut cursor = 0usize;
        for &elem in &self.elements {
            let span = elem.span();
            if span.start > cursor
                && let Some(gap) = source.text().get(cursor..span.start)
            {
                out.push_str(gap);
            }
            if span.end > span.start {
                out.push_str(elem.text(source));
                cursor = span.end;
            }
        }
        if cursor < source.text().len()
            && let Some(tail) = source.text().get(cursor..)
        {
            out.push_str(tail);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use lang_source::span::{FileId, SourceFile};

    use super::*;

    #[test]
    fn deterministic_prng_cst_reconstruct_is_byte_lossless() {
        struct SplitMix64(u64);
        impl SplitMix64 {
            fn next(&mut self) -> u64 {
                self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
                let mut z = self.0;
                z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
                z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
                z ^ (z >> 31)
            }
        }

        const PIECES: &[&str] = &[
            " ",
            "\t",
            "\n",
            "fn ",
            "let ",
            "mut ",
            "^mut ",
            "&^mut ",
            "pkg ",
            "sub ",
            "type ",
            "T1",
            "V2",
            "PI",
            "0.1",
            "0..=10",
            "!<int, str>",
            ">>==",
            "a??b",
            "a?.0.1",
            "-- comment\n",
            "\"hi {x}\"",
            "#\"raw\"#",
            "bytes\"\\x41\"",
            "._",
        ];
        let mut rng = SplitMix64(0xC570_1234_5678_9ABC);
        for case in 0..80 {
            let mut text = String::new();
            let count = 5 + (rng.next() as usize % 20);
            for _ in 0..count {
                let idx = rng.next() as usize % PIECES.len();
                if let Some(piece) = PIECES.get(idx) {
                    text.push_str(piece);
                }
            }
            let src = SourceFile::from_bytes(
                FileId(100 + case),
                PathBuf::from("pkg/prop.ril"),
                text.as_bytes(),
            )
            .unwrap_or_else(|e| lang_source::ice!("{e:?}"));
            let cst = CstFile::lex(&src);
            assert_eq!(cst.reconstruct(&src), src.text(), "case {case}: {text:?}");
        }
    }
}
