use lang_hir::{DefinitionId, File};
use lang_source::{
    diag::Code,
    span::{FileId, SourceFile, Span},
    target::CompileTarget,
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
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
    let program = lang_hir::lower_for_target(vec![file], CALLER.file, CompileTarget::JsNode)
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

#[test]
fn bit_layout_runs_from_bound_data_and_reports_errors_at_the_caller() -> Result<(), String> {
    let program = check("use std/bit_layout\npub meta fn plan(value: int) -> int { value }\n")?;
    let layout = function(&program, "std/bit_layout", "plan")?;
    let local = function(&program, "pkg/caller", "plan")?;
    let view = |nodes| {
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
                ("inputs".into(), Value::Array(vec![slot])),
                ("nodes".into(), Value::Array(nodes)),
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
                    Value::Array(vec![tag("Input", vec![integer(0), integer(8)])])
                ),
                ("limits".into(), Value::Array(vec![integer(256)])),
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
    let foreign_caller = Span::new(FileId(42), 0, 1);
    assert!(
        program
            .evaluate_meta_function(foreign_caller, identity, vec![integer(41)])
            .is_err()
    );
    Ok(())
}
