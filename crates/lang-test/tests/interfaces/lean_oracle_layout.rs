use std::collections::BTreeMap;

use lang_driver::Driver;
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};
use lang_ty::Value;
use serde::{Deserialize, Serialize};

use super::lean_oracle::{query, require_horn_oracle};

#[derive(Serialize)]
struct LeanFieldSpec {
    size: u64,
    align: u64,
}

#[derive(Serialize)]
struct LeanLayoutQuery {
    fields: Vec<LeanFieldSpec>,
    is_packed: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    min_align: Option<u64>,
}

#[derive(Debug, Deserialize, Eq, PartialEq)]
struct LeanLayoutAnswer {
    offsets: Vec<u64>,
    total_size: u64,
    total_align: u64,
}

fn meta_const_u64(typed: &lang_ty::TypedProgram, name: &str) -> Result<u64, String> {
    let empty_s = BTreeMap::new();
    let empty_t = BTreeMap::new();
    let (def_id, def) = typed
        .hir
        .definitions()
        .find(|(_, d)| !typed.hir.is_stdlib_file(d.name.span.file) && d.name.value == name)
        .ok_or_else(|| format!("missing meta let `{name}`"))?;
    let stmt_id = def
        .stmt
        .ok_or_else(|| format!("missing stmt for `{name}`"))?;
    let ast = &typed.hir.file(def.name.span.file).ast;
    let lang_syntax::syntax::StmtKind::Binding(b) = &ast.stmt(stmt_id).value.kind else {
        return Err(format!("expected Binding for `{name}`"));
    };
    let val_expr = b
        .value
        .ok_or_else(|| format!("missing initializer for `{name}`"))?;
    let span = ast.expr(val_expr).span;
    let val = typed
        .static_value(span, &empty_s, &empty_t)
        .map_err(|e| format!("static_value failed for `{name}`: {e:?}"))?
        .or_else(|| typed.staging.static_values.get(&span).cloned())
        .ok_or_else(|| format!("no static value for `{name}` ({def_id:?})"))?;
    let Value::Int(n) = val else {
        return Err(format!(
            "expected integer static value for `{name}`, got {val:?}"
        ));
    };
    n.to_string()
        .parse::<u64>()
        .map_err(|_| format!("invalid u64 `{n}` for `{name}`"))
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn freestanding_c_layouts_and_meta_offsets_agree_with_lean() {
    let oracle = require_horn_oracle();

    let source = r#"
@no(gc, panic)
use std/meta
use std/sys
use std/core::(U8, U16, U32, I32, U64)

meta[Sys::Layout::(.{ c: true })]
pub type nom HeaderC(.{ tag: U8, len: U32, flags: U8, seq: U64 })

meta[Sys::Layout::(.{ c: true, packed: true })]
pub type nom HeaderPacked(.{ tag: U8, len: U32, flags: U8, seq: U64 })

meta[Sys::Layout::(.{ c: true, align: 16 })]
pub type nom HeaderAlign16(.{ tag: U8, len: U32, flags: U8, seq: U64 })

meta[Sys::Layout::(.{ c: true, packed: true, align: 8 })]
pub type nom HeaderPackedAlign8(.{ tag: U8, len: U32, flags: U8, seq: U64 })

meta[Sys::Layout::(.{ c: true, align: 16 })]
pub type nom Vertex(.{ pos: [3]f32, pad: f32, uv: [2]f32 })

meta[Sys::Layout::(.{ c: true })]
pub type nom NestedPacket(.{ hdr: HeaderPacked, payload: [4]I32, tail: U16 })

meta let H_C_SIZE: int = Meta::size_of(<HeaderC>)
meta let H_C_ALIGN: int = Meta::align_of(<HeaderC>)
meta let H_C_O0: int = Meta::offset_of(<HeaderC>, "tag")
meta let H_C_O1: int = Meta::offset_of(<HeaderC>, "len")
meta let H_C_O2: int = Meta::offset_of(<HeaderC>, "flags")
meta let H_C_O3: int = Meta::offset_of(<HeaderC>, "seq")

meta let H_P_SIZE: int = Meta::size_of(<HeaderPacked>)
meta let H_P_ALIGN: int = Meta::align_of(<HeaderPacked>)
meta let H_P_O0: int = Meta::offset_of(<HeaderPacked>, "tag")
meta let H_P_O1: int = Meta::offset_of(<HeaderPacked>, "len")
meta let H_P_O2: int = Meta::offset_of(<HeaderPacked>, "flags")
meta let H_P_O3: int = Meta::offset_of(<HeaderPacked>, "seq")

meta let H_A16_SIZE: int = Meta::size_of(<HeaderAlign16>)
meta let H_A16_ALIGN: int = Meta::align_of(<HeaderAlign16>)
meta let H_A16_O0: int = Meta::offset_of(<HeaderAlign16>, "tag")
meta let H_A16_O1: int = Meta::offset_of(<HeaderAlign16>, "len")
meta let H_A16_O2: int = Meta::offset_of(<HeaderAlign16>, "flags")
meta let H_A16_O3: int = Meta::offset_of(<HeaderAlign16>, "seq")

meta let H_PA8_SIZE: int = Meta::size_of(<HeaderPackedAlign8>)
meta let H_PA8_ALIGN: int = Meta::align_of(<HeaderPackedAlign8>)
meta let H_PA8_O0: int = Meta::offset_of(<HeaderPackedAlign8>, "tag")
meta let H_PA8_O1: int = Meta::offset_of(<HeaderPackedAlign8>, "len")
meta let H_PA8_O2: int = Meta::offset_of(<HeaderPackedAlign8>, "flags")
meta let H_PA8_O3: int = Meta::offset_of(<HeaderPackedAlign8>, "seq")

meta let V_SIZE: int = Meta::size_of(<Vertex>)
meta let V_ALIGN: int = Meta::align_of(<Vertex>)
meta let V_O0: int = Meta::offset_of(<Vertex>, "pos")
meta let V_O1: int = Meta::offset_of(<Vertex>, "pad")
meta let V_O2: int = Meta::offset_of(<Vertex>, "uv")

meta let N_SIZE: int = Meta::size_of(<NestedPacket>)
meta let N_ALIGN: int = Meta::align_of(<NestedPacket>)
meta let N_O0: int = Meta::offset_of(<NestedPacket>, "hdr")
meta let N_O1: int = Meta::offset_of(<NestedPacket>, "payload")
meta let N_O2: int = Meta::offset_of(<NestedPacket>, "tail")

pub fn probe(
    a: HeaderC,
    b: HeaderPacked,
    c: HeaderAlign16,
    d: HeaderPackedAlign8,
    e: Vertex,
    f: NestedPacket,
) -> U32 {
    let _ = a
    let _ = b
    let _ = c
    let _ = d
    let _ = e
    let _ = f
    0
}
"#;

    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let (typed, _) = Driver.analyze(&pkg).expect("analyze layout module");

    let header_fields = || {
        vec![
            LeanFieldSpec { size: 1, align: 1 },
            LeanFieldSpec { size: 4, align: 4 },
            LeanFieldSpec { size: 1, align: 1 },
            LeanFieldSpec { size: 8, align: 8 },
        ]
    };

    let queries = vec![
        LeanLayoutQuery {
            fields: header_fields(),
            is_packed: false,
            min_align: None,
        },
        LeanLayoutQuery {
            fields: header_fields(),
            is_packed: true,
            min_align: None,
        },
        LeanLayoutQuery {
            fields: header_fields(),
            is_packed: false,
            min_align: Some(16),
        },
        LeanLayoutQuery {
            fields: header_fields(),
            is_packed: true,
            min_align: Some(8),
        },
        LeanLayoutQuery {
            fields: vec![
                LeanFieldSpec { size: 12, align: 4 }, // [3]f32
                LeanFieldSpec { size: 4, align: 4 },  // f32
                LeanFieldSpec { size: 8, align: 4 },  // [2]f32
            ],
            is_packed: false,
            min_align: Some(16),
        },
        LeanLayoutQuery {
            fields: vec![
                LeanFieldSpec { size: 14, align: 1 }, // HeaderPacked
                LeanFieldSpec { size: 16, align: 4 }, // [4]I32
                LeanFieldSpec { size: 2, align: 2 },  // U16
            ],
            is_packed: false,
            min_align: None,
        },
    ];

    let input = serde_json::to_vec(&queries).expect("serialize layout queries");
    let output = query(&oracle, "layout", &input).expect("Lean layout oracle");
    let lean_answers: Vec<LeanLayoutAnswer> =
        serde_json::from_slice(&output).expect("decode LeanLayoutAnswer list");
    assert_eq!(lean_answers.len(), queries.len());

    let mc = |name: &str| meta_const_u64(&typed, name).expect("meta_const_u64");
    let rust_meta_answers = vec![
        LeanLayoutAnswer {
            offsets: vec![mc("H_C_O0"), mc("H_C_O1"), mc("H_C_O2"), mc("H_C_O3")],
            total_size: mc("H_C_SIZE"),
            total_align: mc("H_C_ALIGN"),
        },
        LeanLayoutAnswer {
            offsets: vec![mc("H_P_O0"), mc("H_P_O1"), mc("H_P_O2"), mc("H_P_O3")],
            total_size: mc("H_P_SIZE"),
            total_align: mc("H_P_ALIGN"),
        },
        LeanLayoutAnswer {
            offsets: vec![
                mc("H_A16_O0"),
                mc("H_A16_O1"),
                mc("H_A16_O2"),
                mc("H_A16_O3"),
            ],
            total_size: mc("H_A16_SIZE"),
            total_align: mc("H_A16_ALIGN"),
        },
        LeanLayoutAnswer {
            offsets: vec![
                mc("H_PA8_O0"),
                mc("H_PA8_O1"),
                mc("H_PA8_O2"),
                mc("H_PA8_O3"),
            ],
            total_size: mc("H_PA8_SIZE"),
            total_align: mc("H_PA8_ALIGN"),
        },
        LeanLayoutAnswer {
            offsets: vec![mc("V_O0"), mc("V_O1"), mc("V_O2")],
            total_size: mc("V_SIZE"),
            total_align: mc("V_ALIGN"),
        },
        LeanLayoutAnswer {
            offsets: vec![mc("N_O0"), mc("N_O1"), mc("N_O2")],
            total_size: mc("N_SIZE"),
            total_align: mc("N_ALIGN"),
        },
    ];

    assert_eq!(
        rust_meta_answers, lean_answers,
        "Meta::size_of/align_of/offset_of disagreed with Lean Layout oracle"
    );

    // Cross-check `TypedProgram::flat_layout_info` for all 6 struct parameter types too.
    let probe_id = typed
        .hir
        .definitions()
        .find(|(_, d)| !typed.hir.is_stdlib_file(d.name.span.file) && d.name.value == "probe")
        .map(|(id, _)| id)
        .expect("probe fn");
    let params = &typed
        .callables
        .get(&probe_id)
        .expect("probe callable")
        .parameters;
    assert_eq!(params.len(), lean_answers.len());
    for (param, expected) in params.iter().zip(&lean_answers) {
        let info = typed
            .flat_layout_info(&param.ty)
            .expect("resolved layout")
            .expect("flat layout");
        assert_eq!(
            info,
            (expected.total_size, expected.total_align),
            "TypedProgram::flat_layout_info disagreed with Lean for {:?}",
            param.ty
        );
    }
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn non_power_of_two_align_rejected_matching_lean_redline() {
    let _ = require_horn_oracle();
    let bad_src = r#"
use std/sys
use std/core::U32

meta[Sys::Layout::(.{ align: 3 })]
pub type nom BadAlign(.{ x: U32 })

fn main() -> () { () }
"#;
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), bad_src.as_bytes().to_vec());
    let checked = Driver.check(&pkg, Stage::Type);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0364)),
        "expected E0364 for non-power-of-two align(3) matching Lean redline_non_pow2_bitmask_mismatch, got: {:?}",
        checked.result.diagnostics
    );
}
