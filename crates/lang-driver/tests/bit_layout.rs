use lang_driver::bit_layout::{Expression, Input, Plan, Token, View, plan_for_call};
use lang_source::{
    diag::Code,
    span::{FileId, SourceFile},
    target::CompileTarget,
};
use lang_syntax::{
    lexer,
    macro_syntax::{MacroExpression, TokenGroup},
    parser::{self, FileKind},
    syntax::Expr,
};
use lang_ty::tir::TirBinaryOp;
use num_bigint::BigInt;

fn body(text: &str) -> Result<(SourceFile, TokenGroup), String> {
    let source = SourceFile::from_bytes(
        FileId(421),
        "pkg/domain.ril".into(),
        format!("fn test() -> int {{ macro(bits {{ {text} }}) }}").as_bytes(),
    )
    .map_err(|diagnostic| diagnostic.message)?;
    let tokens = lexer::lex(&source).map_err(|diagnostic| diagnostic.message)?;
    let syntax = parser::parse(&source, &tokens, FileKind::Module)
        .map_err(|diagnostic| diagnostic.message)?;
    let body = syntax
        .expressions()
        .find_map(|node| match &node.value {
            Expr::Macro(expression) => match expression.as_ref() {
                MacroExpression::Call(call) => call.body.clone(),
                _ => None,
            },
            _ => None,
        })
        .ok_or("missing macro body")?;
    Ok((source, body))
}

fn byte(name: Option<&str>) -> Input {
    Input {
        name: name.map(str::to_string),
        width: Some(8),
        required_width: Some(8),
    }
}

#[test]
fn strict_slot_order_and_nested_operations_are_preserved() -> Result<(), String> {
    let (source, group) = body("xor (first | {read({ value })})[4..12] -- key next\n{key}")?;
    let inputs = vec![byte(Some("first")), byte(None), byte(None)];
    let view = View::from_tokens(&source, inputs.clone(), &group.content)
        .map_err(|diagnostic| diagnostic.message)?;
    assert_eq!(
        view.nodes,
        vec![
            Token::Word("xor".into()),
            Token::Parentheses(vec![
                Token::Word("first".into()),
                Token::Word("|".into()),
                Token::Input(1)
            ]),
            Token::Brackets(vec![
                Token::Number(4.into()),
                Token::Word("..".into()),
                Token::Number(12.into())
            ]),
            Token::Input(2),
        ]
    );
    let plan = plan_for_call(
        &source,
        group.span(),
        CompileTarget::Native,
        None,
        inputs,
        &group.content,
    )
    .map_err(|diagnostic| diagnostic.message)?;
    let binary =
        |operator, left, right| Expression::Binary(operator, Box::new(left), Box::new(right));
    let mask = binary(
        TirBinaryOp::BitAnd,
        Expression::Input(0, 8),
        Expression::Constant(15.into()),
    );
    let left = binary(TirBinaryOp::Shl, mask, Expression::Constant(4.into()));
    let right = binary(
        TirBinaryOp::Shr,
        Expression::Input(1, 8),
        Expression::Constant(4.into()),
    );
    let selected = binary(TirBinaryOp::BitOr, left, right);
    assert_eq!(
        plan,
        Plan {
            roots: vec![binary(
                TirBinaryOp::BitXor,
                selected,
                Expression::Input(2, 8)
            )],
            limits: vec![256.into()],
        }
    );
    Ok(())
}

#[test]
fn arbitrary_precision_and_static_dependency_budgets() -> Result<(), String> {
    let (source, group) = body("0x1_0000_0000_0000_0000:65")?;
    let plan = |target, budget| {
        plan_for_call(
            &source,
            group.span(),
            target,
            budget,
            vec![],
            &group.content,
        )
    };
    let expected = Plan {
        roots: vec![Expression::Constant(BigInt::from(1) << 64)],
        limits: vec![BigInt::from(1) << 65],
    };
    for target in [CompileTarget::Native, CompileTarget::JsBrowser] {
        assert_eq!(
            plan(target, None).map_err(|diagnostic| diagnostic.message)?,
            expected
        );
        let Err(error) = plan(target, Some(1)) else {
            return Err("low budget reused a high-budget result".into());
        };
        assert_eq!(error.code, Some(Code::E0811), "{error:?}");
        assert_eq!(error.primary, Some(group.span()));
        assert_eq!(
            plan(target, None).map_err(|diagnostic| diagnostic.message)?,
            expected
        );
    }
    Ok(())
}

#[test]
fn invalid_inputs_and_layouts_report_original_source_positions() -> Result<(), String> {
    for (text, inputs, expected, underlined) in [
        (
            "xor {valid} (not {missing})",
            vec![byte(None)],
            Code::E0314,
            "{missing}",
        ),
        (
            "not {quote operation()}",
            vec![byte(None)],
            Code::E0120,
            "{quote operation()}",
        ),
        ("not macro[read()]", vec![], Code::E0120, "macro"),
        (
            "xor {value} (not {signed})",
            vec![
                byte(None),
                Input {
                    name: None,
                    width: None,
                    required_width: None,
                },
            ],
            Code::E0832,
            "{signed}",
        ),
        (
            "xor {value} (not signed)",
            vec![
                Input {
                    name: Some("signed".into()),
                    width: None,
                    required_width: None,
                },
                byte(None),
            ],
            Code::E0832,
            "signed",
        ),
        (
            "{byte} -> 7",
            vec![byte(None)],
            Code::E0832,
            "{ {byte} -> 7 }",
        ),
    ] {
        let (source, group) = body(text)?;
        let Err(error) = plan_for_call(
            &source,
            group.span(),
            CompileTarget::Native,
            None,
            inputs,
            &group.content,
        ) else {
            return Err(format!("unexpectedly accepted {text}"));
        };
        assert_eq!(error.code, Some(expected), "{text}: {error:?}");
        let span = error.primary.ok_or("missing source position")?;
        assert_eq!(span.file, source.id());
        assert_eq!(
            source.text().get(span.start..span.end),
            Some(underlined),
            "{text}"
        );
    }
    Ok(())
}
