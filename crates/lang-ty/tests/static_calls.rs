use lang_hir::{DefinitionId, File};
use lang_source::{
    diag::Code,
    span::{FileId, SourceFile, Span},
    target::CompileTarget,
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
    syntax::{Name, Path, Segment},
};
use lang_ty::{Ty, TypedProgram, Value};

const CALLER: Span = Span::new(FileId(1), 0, 1);

fn check(source: &str) -> Result<TypedProgram, String> {
    let source = SourceFile::from_bytes(CALLER.file, "pkg/caller.ril".into(), source.as_bytes())
        .map_err(|diagnostic| diagnostic.message)?;
    let tokens = lexer::lex(&source).map_err(|diagnostic| diagnostic.message)?;
    let syntax = parser::parse(&source, &tokens, FileKind::Module)
        .map_err(|diagnostic| diagnostic.message)?;
    let file = File::new(source, FileKind::Module, syntax, tokens);
    let program = lang_ty::lower_for_target(vec![file], CALLER.file, CompileTarget::JsNode)
        .map_err(|errors| format!("{errors:?}"))?;
    lang_ty::check(program, None).map_err(|errors| format!("{errors:?}"))
}

fn function(program: &TypedProgram, module: &str, name: &str) -> Result<DefinitionId, String> {
    let scope = program
        .hir
        .module_scopes()
        .find_map(|(path, scope)| (path == std::path::Path::new(module)).then_some(scope))
        .ok_or_else(|| format!("missing module {module}"))?;
    program
        .hir
        .scope_entries(scope)
        .into_iter()
        .find_map(|(member, resolution, _)| {
            (member == name).then(|| resolution.definition()).flatten()
        })
        .ok_or_else(|| format!("missing {module}::{name}"))
}

fn integer(value: i32) -> Value {
    Value::Int(value.into())
}

fn tag(name: &str, fields: Vec<Value>) -> Value {
    Value::Tag(name.into(), fields)
}

fn helper_path(name: &str) -> Path {
    Path {
        span: CALLER,
        segments: vec![Segment {
            name: Name::new(name.to_owned(), CALLER),
            arguments: Vec::new(),
        }],
    }
}

#[test]
fn template_data_uses_the_checked_helpers_own_generics_and_entry_guards() -> Result<(), String> {
    let program = check(
        r"
meta fn choose<Element>(values: []Element, fallback: Element) -> Element {
    values?[0] ?? fallback
}
meta fn row<Element |> Meta::Record>(value: Element) -> Element { value }
meta fn positive(value: int) -> int where value > 0 { value }
meta fn head(values: []int) -> int where NonEmpty<values> { values[0] }
",
    )?;
    let entry = Value::Record([("count".to_owned(), integer(2))].into());
    let mut fuel = 10_000;
    for (name, arguments, expected) in [
        (
            "choose",
            vec![Value::Array(vec![].into()), integer(42)],
            integer(42),
        ),
        (
            "choose",
            vec![Value::Array(vec![entry.clone()].into()), entry.clone()],
            entry.clone(),
        ),
        ("row", vec![entry.clone()], entry),
        ("positive", vec![integer(1)], integer(1)),
        (
            "head",
            vec![Value::Array(vec![integer(9)].into())],
            integer(9),
        ),
    ] {
        let before = fuel;
        let actual = program
            .evaluate_template_helper(CALLER, &helper_path(name), arguments, &mut fuel)
            .map_err(|issues| format!("{name}: {issues:?}"))?;
        assert_eq!(actual, expected);
        assert!(fuel < before);
    }
    for (name, arguments, code) in [
        (
            "choose",
            vec![Value::Array(vec![integer(1)].into()), Value::Bool(false)],
            Code::E0301,
        ),
        ("positive", vec![integer(0)], Code::E0364),
        ("head", vec![Value::Array(vec![].into())], Code::E0364),
    ] {
        let before = fuel;
        let Err(errors) =
            program.evaluate_template_helper(CALLER, &helper_path(name), arguments, &mut fuel)
        else {
            return Err(format!("invalid arguments to {name} were accepted"));
        };
        assert!(
            errors.iter().any(|e| e.code == Some(code)),
            "{name}: {errors:?}"
        );
        assert!(fuel < before);
    }
    assert!(
        program
            .evaluate_template_helper(CALLER, &helper_path("row"), vec![integer(1)], &mut fuel)
            .is_err()
    );
    let mut insufficient = 1;
    let Err(errors) = program.evaluate_template_helper(
        CALLER,
        &helper_path("positive"),
        vec![integer(1)],
        &mut insufficient,
    ) else {
        return Err("the helper exceeded its shared budget".into());
    };
    assert!(
        errors.iter().any(|e| e.code == Some(Code::E0811)),
        "{errors:?}"
    );
    assert_eq!(insufficient, 0);
    Ok(())
}

#[test]
fn bit_layout_runs_from_bound_data_and_reports_errors_at_the_caller() -> Result<(), String> {
    let program = check("use std/bit_layout\npub meta fn plan(value: int) -> int { value }\n")?;
    let layout = function(&program, "std/bit_layout", "plan")?;
    let local = function(&program, "pkg/caller", "plan")?;
    let view = |nodes: Vec<Value>| {
        let slot = Value::Record(
            [
                ("name".into(), tag("None", vec![])),
                ("width".into(), tag("Some", vec![integer(8)])),
                ("required_width".into(), tag("Some", vec![integer(8)])),
            ]
            .into(),
        );
        Value::Record(
            [
                ("inputs".into(), Value::Array(vec![slot].into())),
                ("nodes".into(), Value::Array(nodes.into())),
            ]
            .into(),
        )
    };
    let input = tag("Input", vec![integer(0)]);
    let output = program
        .evaluate_meta_function(CALLER, layout, vec![view(vec![input.clone()])])
        .map_err(|errors| format!("{errors:?}"))?;
    assert_eq!(
        output,
        Value::Record(
            [
                (
                    "roots".into(),
                    Value::Array(vec![tag("Input", vec![integer(0), integer(8)])].into())
                ),
                ("limits".into(), Value::Array(vec![integer(256)].into())),
            ]
            .into()
        )
    );
    let local_output = program
        .evaluate_meta_function(CALLER, local, vec![integer(42)])
        .map_err(|errors| format!("{errors:?}"))?;
    assert_eq!(local_output, integer(42));
    for (tokens, expected) in [
        (
            vec![
                input,
                tag("Word", vec![Value::Str("->".into())]),
                tag("Number", vec![integer(7)]),
            ],
            Code::E0832,
        ),
        (vec![tag("Input", vec![])], Code::E0301),
        (vec![tag("Unknown", vec![])], Code::E0301),
        (
            vec![tag("Input", vec![Value::Type(Box::new(Ty::Int))])],
            Code::E0816,
        ),
    ] {
        let Err(errors) = program.evaluate_meta_function(CALLER, layout, vec![view(tokens)]) else {
            return Err("invalid static input was accepted".into());
        };
        assert!(
            errors
                .iter()
                .any(|error| error.code == Some(expected) && error.primary == Some(CALLER)),
            "{errors:?}"
        );
    }
    Ok(())
}

#[test]
fn host_values_do_not_confer_import_or_representation_access() -> Result<(), String> {
    let program = check(
        r#"
pub type(sub) sum Secret { Hidden(int) }
pub meta fn reveal(secret: Secret) -> int {
    match secret { Secret::Hidden(number) -> number }
}
pub meta fn create(number: int) -> Secret { Secret::Hidden(number) }
"#,
    )?;
    for (module, name, argument, expected) in [
        ("std/bit_layout", "plan", Value::Unit, Code::E0201),
        (
            "pkg/caller",
            "reveal",
            tag("Hidden", vec![integer(1)]),
            Code::E0308,
        ),
        ("pkg/caller", "create", integer(1), Code::E0308),
    ] {
        let identity = function(&program, module, name)?;
        let Err(errors) = program.evaluate_meta_function(CALLER, identity, vec![argument]) else {
            return Err(format!("invalid call to {name} was accepted"));
        };
        assert!(
            errors.iter().any(|error| error.code == Some(expected)),
            "{name}: {errors:?}"
        );
    }
    Ok(())
}

#[test]
fn static_calls_enforce_visibility_shapes_targets_and_fuel() -> Result<(), String> {
    let program = check(
        r#"
use std/platform

meta fn private_helper(value: int) -> int { value + 1 }
pub fn runtime(value: int) -> int { value + 2 }
pub meta fn increment(value: int) -> int { private_helper(value) }
pub meta fn bounded(value: 0..256) -> int { value }
pub meta fn count(limit: int) -> int { per 0..limit, 0 as total { total + 1 } }
pub meta fn generic<T>(value: T) -> T { value }
meta[Platform::NATIVE_SYS]
pub meta fn native_only(value: int) -> int { value }
"#,
    )?;
    for (name, arguments, expected) in [
        ("private_helper", vec![integer(2)], Code::E0201),
        ("runtime", vec![integer(2)], Code::E0810),
        ("increment", vec![], Code::E0314),
        ("increment", vec![Value::Bool(true)], Code::E0301),
        ("bounded", vec![integer(256)], Code::E0364),
        ("count", vec![integer(10001)], Code::E0811),
        ("generic", vec![integer(1)], Code::E0816),
        ("native_only", vec![integer(1)], Code::E0911),
    ] {
        let identity = function(&program, "pkg/caller", name)?;
        let Err(errors) = program.evaluate_meta_function(CALLER, identity, arguments) else {
            return Err(format!("invalid call to {name} was accepted"));
        };
        assert!(
            errors.iter().any(|error| error.code == Some(expected)),
            "{name}: {errors:?}"
        );
    }
    let identity = function(&program, "pkg/caller", "increment")?;
    let value = program
        .evaluate_meta_function(CALLER, identity, vec![integer(41)])
        .map_err(|errors| format!("{errors:?}"))?;
    assert_eq!(value, integer(42));
    let mut remaining = 30_000;
    let metered = program
        .evaluate_meta_function_metered(CALLER, identity, vec![integer(41)], &mut remaining)
        .map_err(|errors| format!("{errors:?}"))?;
    assert_eq!(metered, value);
    assert!(remaining < 30_000 && remaining > 20_000);
    remaining = 1;
    let Err(errors) =
        program.evaluate_meta_function_metered(CALLER, identity, vec![integer(41)], &mut remaining)
    else {
        return Err("exhausted static budget was accepted".into());
    };
    assert!(errors.iter().any(|error| error.code == Some(Code::E0811)));
    assert_eq!(remaining, 0);
    let foreign_caller = Span::new(FileId(42), 0, 1);
    assert!(
        program
            .evaluate_meta_function(foreign_caller, identity, vec![integer(41)])
            .is_err()
    );
    Ok(())
}
