#![allow(clippy::expect_used, clippy::panic, clippy::indexing_slicing)]

use std::{collections::BTreeMap, fmt::Write as _, fs, process::Command};

use lang_driver::{Driver, c::find_c_compiler};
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

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn generated_48_flat_c_structs_three_way_rust_lean_and_c11_compiler_agree() {
    let oracle = require_horn_oracle();

    // Base field primitives: (ril_type, c_decl_prefix, c_decl_suffix, size, align).
    let prims: [(&str, &str, &str, u64, u64); 12] = [
        ("U8", "uint8_t ", "", 1, 1),
        ("I8", "int8_t ", "", 1, 1),
        ("U16", "uint16_t ", "", 2, 2),
        ("I16", "int16_t ", "", 2, 2),
        ("U32", "uint32_t ", "", 4, 4),
        ("I32", "int32_t ", "", 4, 4),
        ("U64", "uint64_t ", "", 8, 8),
        ("I64", "int64_t ", "", 8, 8),
        ("f32", "float ", "", 4, 4),
        ("f64", "double ", "", 8, 8),
        ("[3]U8", "uint8_t ", "[3]", 3, 1),
        ("[3]f32", "float ", "[3]", 12, 4),
    ];

    let mut ril_src = String::from(
        "@no(gc, panic)\nuse std/meta\nuse std/sys\nuse std/core::(U8, I8, U16, I16, U32, I32, U64, I64)\n\n",
    );
    let mut c_src =
        String::from("#include <stddef.h>\n#include <stdint.h>\n#include <stdalign.h>\n\n");

    let mut queries: Vec<LeanLayoutQuery> = Vec::with_capacity(48);
    let mut field_counts: Vec<usize> = Vec::with_capacity(48);
    let mut state: u64 = 0x1A70_0748_C110_0001u64;
    let mut next_u64 = || -> u64 {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };

    for idx in 0..48usize {
        let is_packed = (idx % 3) == 1;
        let min_align = match idx % 6 {
            2 => Some(4u64),
            3 => Some(8u64),
            4 => Some(16u64),
            5 => Some(32u64),
            _ => None,
        };
        let n_fields = 1 + ((next_u64() as usize) % 6);
        field_counts.push(n_fields);

        let mut layout_parts = vec!["c: true".to_owned()];
        if is_packed {
            layout_parts.push("packed: true".to_owned());
        }
        if let Some(a) = min_align {
            layout_parts.push(format!("align: {a}"));
        }
        let _ = writeln!(
            ril_src,
            "meta[Sys::Layout::(.{{ {} }})]",
            layout_parts.join(", ")
        );

        let mut c_attrs = Vec::new();
        if is_packed {
            c_attrs.push("packed".to_owned());
        }
        if let Some(a) = min_align {
            c_attrs.push(format!("aligned({a})"));
        }
        if c_attrs.is_empty() {
            let _ = writeln!(c_src, "typedef struct {{");
        } else {
            let _ = writeln!(
                c_src,
                "typedef struct __attribute__(({})) {{",
                c_attrs.join(", ")
            );
        }

        let mut ril_fields = Vec::with_capacity(n_fields);
        let mut lean_fields = Vec::with_capacity(n_fields);
        for fi in 0..n_fields {
            let p_idx = (next_u64() as usize) % prims.len();
            let (ril_ty, c_pre, c_suf, sz, al) = prims[p_idx];
            ril_fields.push(format!("f{fi}: {ril_ty}"));
            lean_fields.push(LeanFieldSpec {
                size: sz,
                align: al,
            });
            let _ = writeln!(c_src, "    {c_pre}f{fi}{c_suf};");
        }
        let _ = writeln!(
            ril_src,
            "pub type nom S{idx}(.{{ {} }})",
            ril_fields.join(", ")
        );
        let _ = writeln!(c_src, "}} S{idx};\n");

        let _ = writeln!(ril_src, "meta let S{idx}_SZ: int = Meta::size_of(<S{idx}>)");
        let _ = writeln!(
            ril_src,
            "meta let S{idx}_AL: int = Meta::align_of(<S{idx}>)"
        );
        for fi in 0..n_fields {
            let _ = writeln!(
                ril_src,
                "meta let S{idx}_O{fi}: int = Meta::offset_of(<S{idx}>, \"f{fi}\")"
            );
        }
        ril_src.push('\n');

        queries.push(LeanLayoutQuery {
            fields: lean_fields,
            is_packed,
            min_align,
        });
    }

    let params_str: Vec<String> = (0..48).map(|i| format!("p{i}: S{i}")).collect();
    let _ = writeln!(ril_src, "pub fn probe({}) -> U32 {{", params_str.join(", "));
    for i in 0..48 {
        let _ = writeln!(ril_src, "    let _ = p{i}");
    }
    ril_src.push_str("    0\n}\n");

    // 1. Rust analysis + Meta::size_of/align_of/offset_of + TypedProgram::flat_layout_info.
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.insert(pkg.entry.clone(), ril_src.as_bytes().to_vec());
    let (typed, _) = Driver
        .analyze(&pkg)
        .expect("analyze 48-struct layout module");

    // 2. Lean `horn-oracle layout` batch.
    let input = serde_json::to_vec(&queries).expect("serialize 48 layout queries");
    let output = query(&oracle, "layout", &input).expect("Lean layout oracle batch");
    let lean_answers: Vec<LeanLayoutAnswer> =
        serde_json::from_slice(&output).expect("decode 48 LeanLayoutAnswers");
    assert_eq!(lean_answers.len(), 48);

    let probe_id = typed
        .hir
        .definitions()
        .find(|(_, d)| !typed.hir.is_stdlib_file(d.name.span.file) && d.name.value == "probe")
        .map(|(id, _)| id)
        .expect("probe fn");
    let probe_params = &typed
        .callables
        .get(&probe_id)
        .expect("probe callable")
        .parameters;
    assert_eq!(probe_params.len(), 48);

    for (idx, ((lean_ans, &nf), param)) in lean_answers
        .iter()
        .zip(&field_counts)
        .zip(probe_params)
        .enumerate()
    {
        let sz = meta_const_u64(&typed, &format!("S{idx}_SZ")).expect("size_of");
        let al = meta_const_u64(&typed, &format!("S{idx}_AL")).expect("align_of");
        let mut offsets = Vec::with_capacity(nf);
        for fi in 0..nf {
            offsets.push(meta_const_u64(&typed, &format!("S{idx}_O{fi}")).expect("offset_of"));
        }
        let rust_ans = LeanLayoutAnswer {
            offsets,
            total_size: sz,
            total_align: al,
        };
        assert_eq!(
            &rust_ans, lean_ans,
            "S{idx}: Rust Meta layout disagreed with Lean oracle"
        );
        let flat_info = typed
            .flat_layout_info(&param.ty)
            .expect("resolved flat layout")
            .expect("flat struct layout");
        assert_eq!(
            flat_info,
            (lean_ans.total_size, lean_ans.total_align),
            "S{idx}: flat_layout_info disagreed with Lean oracle"
        );

        // Emit C11 `_Static_assert`s verifying host C compiler agrees on sizeof, alignof, offsetof.
        let _ = writeln!(
            c_src,
            "_Static_assert(sizeof(S{idx}) == {}u, \"S{idx} sizeof\");",
            lean_ans.total_size
        );
        let _ = writeln!(
            c_src,
            "_Static_assert(_Alignof(S{idx}) == {}u, \"S{idx} alignof\");",
            lean_ans.total_align
        );
        for (fi, &off) in lean_ans.offsets.iter().enumerate() {
            let _ = writeln!(
                c_src,
                "_Static_assert(offsetof(S{idx}, f{fi}) == {off}u, \"S{idx}.f{fi} offsetof\");"
            );
        }
    }

    // 3. Cross-check all 48 structs with real host C11 compiler (`-std=c11 -fsyntax-only`).
    let dir = tempfile::tempdir().expect("tempdir");
    let c_path = dir.path().join("layout_check_48.c");
    fs::write(&c_path, &c_src).expect("write layout_check_48.c");
    let cc = find_c_compiler(None).expect("C11 compiler available");
    let out = Command::new(&cc)
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-fsyntax-only")
        .arg(&c_path)
        .output()
        .expect("invoke C11 compiler");
    assert!(
        out.status.success(),
        "C11 compiler disagreed with Rust+Lean layout:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // Optional 32-bit freestanding RISC-V cross-check when `clang` supports `--target=riscv32-unknown-elf`.
    if let Ok(rv) = Command::new("clang")
        .arg("-std=c11")
        .arg("-ffreestanding")
        .arg("--target=riscv32-unknown-elf")
        .arg("-fsyntax-only")
        .arg(&c_path)
        .output()
        && !String::from_utf8_lossy(&rv.stderr).contains("unknown target")
        && !String::from_utf8_lossy(&rv.stderr).contains("file not found")
    {
        assert!(
            rv.status.success(),
            "clang riscv32 freestanding disagreed with Rust+Lean layout:\n{}",
            String::from_utf8_lossy(&rv.stderr)
        );
    }
}
