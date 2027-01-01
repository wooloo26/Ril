use lang_driver::bit_layout::{
    Computation, Expression, Input, Plan, Token, View, build_plan, plan_for_call,
};
use lang_hir::domain::{Expression as IntegerExpression, Operator};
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
        Computation::Fixed(Plan {
            roots: vec![binary(
                TirBinaryOp::BitXor,
                selected,
                Expression::Input(2, 8)
            )],
            limits: vec![256.into()],
        })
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
    let expected = Computation::Fixed(Plan {
        roots: vec![Expression::Constant(BigInt::from(1) << 64)],
        limits: vec![BigInt::from(1) << 65],
    });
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
            "not {quote(operation())}",
            vec![byte(None)],
            Code::E0120,
            "{quote(operation())}",
        ),
        ("not quote[read()]", vec![], Code::E0120, "quote"),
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
        ("byte[0..9]", vec![byte(Some("byte"))], Code::E0832, "9"),
        (
            "(byte | byte)[1..17]",
            vec![byte(Some("byte"))],
            Code::E0832,
            "17",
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
        if text == "byte[0..9]" {
            assert!(error.message.contains("8-bit"), "{error:?}");
        }
        if text == "(byte | byte)[1..17]" {
            assert!(error.message.contains("16-bit"), "{error:?}");
        }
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

fn integer_plan(
    source: &SourceFile,
    span: lang_source::span::Span,
    inputs: &[Input],
    nodes: &[lang_syntax::macro_syntax::TokenTree],
) -> Result<IntegerExpression, lang_source::diag::Diagnostic> {
    let plan = build_plan(
        source,
        span,
        CompileTarget::Native,
        lang_source::DEFAULT_STATIC_BUDGET,
        inputs.to_vec(),
        nodes,
    )?;
    let [(expression, None)]: [(_, _); 1] = plan.results.try_into().map_err(|_| {
        lang_source::diag::Diagnostic::error(Code::E0301, span, "expected one integer result")
    })?
    else {
        return Err(lang_source::diag::Diagnostic::error(
            Code::E0301,
            span,
            "expected unbounded output",
        ));
    };
    Ok(expression)
}

fn integer_input(name: Option<&str>) -> Input {
    Input {
        name: name.map(str::to_string),
        width: None,
        required_width: None,
    }
}

#[test]
fn integer_mode_retains_signed_inputs_dynamic_counts_and_unary_complement() -> Result<(), String> {
    let (source, group) =
        body("integer xor (not {-3}) (shift_left value {count})\n(shift_right value count)")?;
    let inputs = [
        byte(Some("value")),
        integer_input(Some("count")),
        integer_input(None),
        integer_input(None),
    ];
    let result = integer_plan(&source, group.span(), &inputs, &group.content)
        .map_err(|error| error.message)?;
    let raw = |index| Box::new(IntegerExpression::Input(index));
    let left = IntegerExpression::Binary(Operator::ShiftLeft, raw(0), raw(3));
    let right = IntegerExpression::Binary(Operator::ShiftRight, raw(0), raw(1));
    let complement = IntegerExpression::Complement(raw(2));
    let pair = IntegerExpression::Binary(Operator::Xor, Box::new(complement), Box::new(left));
    assert_eq!(
        result,
        IntegerExpression::Binary(Operator::Xor, Box::new(pair), Box::new(right))
    );

    // The host must see the original shift count to prove its domain.
    let (source, group) = body("integer shift_left (and 0x1_0000_0000_0000_0000 0b111) 65537")?;
    let result =
        integer_plan(&source, group.span(), &[], &group.content).map_err(|error| error.message)?;
    let literal = |text: &str| -> Result<_, String> {
        let start = source.text().find(text).ok_or("missing literal")?;
        Ok(Box::new(IntegerExpression::IntegerLiteral(
            source.span(start, start + text.len()),
        )))
    };
    let pair = IntegerExpression::Binary(
        Operator::And,
        literal("0x1_0000_0000_0000_0000")?,
        literal("0b111")?,
    );
    assert_eq!(
        result,
        IntegerExpression::Binary(Operator::ShiftLeft, Box::new(pair), literal("65537")?,)
    );
    Ok(())
}

#[test]
fn integer_mode_rejects_layouts_and_unbound_inputs() -> Result<(), String> {
    for text in [
        "integer",
        "not 1",
        "integer not",
        "integer not 1 2",
        "integer 1 | 2",
        "integer 1 -> 1",
        "integer 1:8",
        "integer 1[0..1]",
        "integer or (1 | 2) 3",
        "integer shift_right 1",
        "integer shift_left 1 2 3",
        "integer xor 7",
        "integer -3",
        "integer 1.5",
        "integer true",
        "integer \"text\"",
        "integer unknown",
        "integer {missing}",
        "integer quote[read()]",
    ] {
        let (source, group) = body(text)?;
        let Err(error) = integer_plan(&source, group.span(), &[], &group.content) else {
            return Err(format!("unexpectedly accepted {text}"));
        };
        assert_eq!(
            error.primary.map(|position| position.file),
            Some(source.id())
        );
    }

    let (source, group) = body("integer or number number")?;
    let input = integer_input(Some("number"));
    let result = integer_plan(
        &source,
        group.span(),
        std::slice::from_ref(&input),
        &group.content,
    )
    .map_err(|error| error.message)?;
    assert_eq!(
        result,
        IntegerExpression::Binary(
            Operator::Or,
            Box::new(IntegerExpression::Input(0)),
            Box::new(IntegerExpression::Input(0))
        )
    );
    for inputs in [
        vec![input.clone(), input.clone()],
        vec![input.clone(), integer_input(None)],
        vec![integer_input(None), input],
    ] {
        assert!(integer_plan(&source, group.span(), &inputs, &group.content).is_err());
    }
    Ok(())
}

#[test]
fn variadic_integer_operands_keep_source_order_in_a_balanced_tree() -> Result<(), String> {
    fn inspect(expression: &IntegerExpression, next: &mut usize) -> Result<usize, String> {
        match expression {
            IntegerExpression::Input(index) if index == next => {
                *next += 1;
                Ok(0)
            }
            IntegerExpression::Binary(Operator::Or, left, right) => {
                let left_depth = inspect(left, next)?;
                let right_depth = inspect(right, next)?;
                Ok(1 + left_depth.max(right_depth))
            }
            _ => Err(format!("unexpected operand at slot {next}")),
        }
    }
    let count = 1024;
    let (source, group) = body(&format!("integer or{}", " {read()}".repeat(count)))?;
    let inputs = vec![integer_input(None); count];
    let result = integer_plan(&source, group.span(), &inputs, &group.content)
        .map_err(|error| error.message)?;
    let mut next = 0;
    assert_eq!(inspect(&result, &mut next)?, 10);
    assert_eq!(next, count);
    Ok(())
}

#[test]
fn generated_integer_expressions_use_the_registered_layout_planner() -> Result<(), String> {
    let source = SourceFile::from_bytes(
        FileId(421),
        "pkg/user.ril".into(),
        br#"
quote fn complement(value: int) -> int { macro(bits { integer not {value} }) }
pub fn invert(value: int) -> int { macro(complement(value)) }
"#,
    )
    .map_err(|error| error.message)?;
    let tokens = lexer::lex(&source).map_err(|error| error.message)?;
    let syntax =
        parser::parse(&source, &tokens, FileKind::Module).map_err(|error| error.message)?;
    let mut file = lang_hir::File::new(source, FileKind::Module, syntax, tokens);
    file.set_domain_planner(build_plan);
    let program =
        lang_hir::lower(vec![file], FileId(421)).map_err(|errors| format!("{errors:?}"))?;
    let typed = lang_ty::check(program, None).map_err(|errors| format!("{errors:?}"))?;
    let expanded = typed.hir.file(typed.hir.entry);
    assert!(
        expanded
            .ast
            .expressions()
            .any(|node| matches!(&node.value, Expr::Unary { op, .. } if op.value == "~"))
    );
    Ok(())
}
