use std::path::PathBuf;

use lang_driver::Driver;
use lang_source::diag::Code;
use lang_source::span::{FileId, SourceFile};
use lang_test::{Stage, Unit, VirtualPackage};

#[test]
fn opaque_pkg_transparency_sealing_invariants_and_formatter() -> Result<(), String> {
    // 1. Same-package multi-file transparency: wrapper, invariant, sum, linear, and reflection.
    let mut same_pkg = VirtualPackage::new(Unit::Bin);
    same_pkg.insert(
        PathBuf::from("pkg/types.ril"),
        br#"
pkg type InternalTag = str
pub type(pkg) nom Token(.{ id: int, tag: InternalTag })
pub type(pkg) nom Port(1..=65535)
pub type(pkg) sum Mode {
    Fast
    Slow(int)
}
pub linear type(pkg) nom Handle(int)
pub sub StrictSub {
    pub type(sub) nom Sealed(int)
}
"#
        .to_vec(),
    );
    same_pkg.insert(
        PathBuf::from("pkg/ops.ril"),
        br#"
use std/test::assert
use pkg/types::(Token, Port, Mode, Handle, StrictSub)

pub fn make_token(id: int) -> Token {
    Token::(.{ id, tag: "ok" })
}

pub fn read_token(t: Token) -> int {
    let raw: .{ id: int, tag: str } = t._
    assert(raw.id == t._.id && t._.tag == "ok")
    t._.id
}

pub fn make_port(n: 1..=65535) -> Port {
    Port::(n)
}

pub fn port_gt_zero(p: Port) -> Positive {
    p._
}

pub fn score_mode(m: Mode) -> int {
    match m {
        Mode::Fast -> 1
        Mode::Slow(n) -> n
    }
}

pub fn roundtrip_handle(n: int) -> int {
    let h = Handle::(n)
    let Handle::(out) = h
    out
}

pub meta fn checks() -> bool {
    (Meta::type_kind(<Token>) == Meta::TypeKind::Nominal
        && Meta::field_keys(<Token>) == ["id", "tag"]
        && Meta::type_kind(<Mode>) == Meta::TypeKind::Sum
        && Meta::sum_tags(<Mode>) == ["Fast", "Slow"]
        && Meta::type_kind(<StrictSub::Sealed>) == Meta::TypeKind::Nominal
        && !Meta::is_writable(<StrictSub::Sealed>)
        && !Meta::is_composite(<StrictSub::Sealed>))
}
"#
        .to_vec(),
    );
    same_pkg.insert(
        same_pkg.entry.clone(),
        br#"
use std/test::assert
use pkg/types::Mode
use pkg/ops

fn main() -> () {
    assert(meta(Ops::checks()))
    let t = Ops::make_token(7)
    assert(Ops::read_token(t) == 7)
    let p = Ops::make_port(80)
    assert(Ops::port_gt_zero(p) == 80)
    assert(Ops::score_mode(Mode::Fast) == 1)
    assert(Ops::score_mode(Mode::Slow(9)) == 9)
    assert(Ops::roundtrip_handle(42) == 42)
}
"#
        .to_vec(),
    );
    let checked = Driver.check(&same_pkg, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "expected same-package opaque(pkg) usage to pass, got {:?}",
        checked.result.diagnostics
    );

    // 2. Same-package opaque(pkg) with static invariant still rejects invalid construction (E0323)
    //    and disables implicit coercion (E0301).
    let mut bad_inv = VirtualPackage::new(Unit::Bin);
    bad_inv.insert(
        PathBuf::from("pkg/types.ril"),
        b"pub type(pkg) nom Port(1..=65535)\n".to_vec(),
    );
    bad_inv.insert(
        bad_inv.entry.clone(),
        b"use pkg/types::Port\nfn main() -> () { let _ = Port::(0) }\n".to_vec(),
    );
    let checked = Driver.check(&bad_inv, Stage::Type);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0364)),
        "expected E0364 on invalid opaque(pkg) invariant construction, got {:?}",
        checked.result.diagnostics
    );

    let mut bad_coerce = VirtualPackage::new(Unit::Bin);
    bad_coerce.insert(
        PathBuf::from("pkg/types.ril"),
        b"pub type(pkg) nom Port(1..=65535)\n".to_vec(),
    );
    bad_coerce.insert(
        bad_coerce.entry.clone(),
        b"use pkg/types::Port\nfn main() -> () { let _: Port = 80 }\n".to_vec(),
    );
    let checked = Driver.check(&bad_coerce, Stage::Type);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0301)),
        "expected E0301 when implicitly coercing opaque(pkg) with invariant, got {:?}",
        checked.result.diagnostics
    );

    // 3. Cross-package sealing: external package cannot unwrap, construct, match, or reflect opaque(pkg).
    let dep_src = br#"
pub type(pkg) nom Token(.{ id: int })
pub type(pkg) sum Mode {
    Fast
    Slow(int)
}
pub type nom Cursor(.{ data: bytes, sub var pos: int = 0 })
pub fn make_token(id: int) -> Token { Token::(.{ id }) }
pub fn make_cursor(data: bytes) -> new Cursor { Cursor::(.{ data }) }
"#;
    for bad_main in [
        "use dep/types\nfn main() -> () { let t = Types::make_token(1); let _ = t._ }\n",
        "use dep/types::Token\nfn main() -> () { let _ = Token::(.{ id: 1 }) }\n",
        "use dep/types::Mode\nfn main() -> () { let _ = Mode::Fast }\n",
        "use dep/types::Token\nmeta let KEYS = Meta::field_keys(<Token>)\nfn main() -> () {}\n",
        "use dep/types\nfn main() -> () { let c = Types::make_cursor(bytes\"hi\"); let _ = c._.pos }\n",
        "use dep/types\nfn main() -> () { let c = Types::make_cursor(bytes\"hi\"); let _ = c._ }\n",
        "use dep/types::Cursor\nfn main() -> () { let _ = Cursor::(.{ data: bytes\"hi\" }) }\n",
        "use dep/types::Cursor\nmeta let KEYS = Meta::field_keys(<Cursor>)\nfn main() -> () {}\n",
    ] {
        let mut cross = VirtualPackage::new(Unit::Bin);
        cross.insert(PathBuf::from("dep/types.ril"), dep_src.to_vec());
        cross.insert(cross.entry.clone(), bad_main.as_bytes().to_vec());
        let checked = Driver.check(&cross, Stage::Type);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(Code::E0308)),
            "expected E0308 for cross-package opaque(pkg) access `{bad_main}`, got {:?}",
            checked.result.diagnostics
        );
    }

    // Cross-package Meta::type_kind / is_writable / is_composite are scope-invariant,
    // and Tier 1 field access (`c.data`, `Cursor.data`, `Cursor::(.{ data, .. })`) passes.
    let mut cross_meta = VirtualPackage::new(Unit::Bin);
    cross_meta.insert(PathBuf::from("dep/types.ril"), dep_src.to_vec());
    cross_meta.insert(
        cross_meta.entry.clone(),
        br#"
use std/test::assert
use dep/types
use dep/types::(Token, Mode, Cursor)
fn main() -> () {
    assert(meta(Meta::type_kind(<Token>)) == Meta::TypeKind::Nominal)
    assert(meta(!Meta::is_writable(<Token>)))
    assert(meta(Meta::is_composite(<Token>)))
    assert(meta(Meta::type_kind(<Mode>)) == Meta::TypeKind::Sum)
    assert(meta(!Meta::is_writable(<Mode>)))
    assert(meta(Meta::is_composite(<Mode>)))
    assert(meta(Meta::is_writable(<Cursor>)))
    assert(meta(Meta::is_composite(<Cursor>)))
    assert(meta(Meta::type_kind(<Set<int>>)) == Meta::TypeKind::Nominal)
    assert(meta(Meta::is_writable(<Set<int>>)))
    assert(meta(Meta::is_composite(<Set<int>>)))
    let c = Types::make_cursor(bytes"hi")
    let d: Cursor._.data = c._.data
    let Cursor::(.{ data, .. }) = c
    assert(len(d) == 2 && len(data) == 2)
}
"#
        .to_vec(),
    );
    let checked = Driver.check(&cross_meta, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "expected cross-package Meta::type_kind and Tier 1 field access to pass, got {:?}",
        checked.result.diagnostics
    );

    // 4. E0910 Interface Consistency: pkg-sealed cannot wrap file-private types,
    //    while sub-sealed field CAN hold a file-private type.
    let mut bad_leak = VirtualPackage::new(Unit::Lib);
    bad_leak.entry = PathBuf::from("pkg/types.ril");
    bad_leak.insert(
        bad_leak.entry.clone(),
        b"type FilePrivate = .{ x: int }\npub type(pkg) nom Leaked(FilePrivate)\n".to_vec(),
    );
    let checked = Driver.check(&bad_leak, Stage::Hir);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0910)),
        "expected E0910 when pkg-sealed wraps file-private type, got {:?}",
        checked.result.diagnostics
    );

    let mut sub_field_ok = VirtualPackage::new(Unit::Lib);
    sub_field_ok.entry = PathBuf::from("pkg/types.ril");
    sub_field_ok.insert(
        sub_field_ok.entry.clone(),
        b"type FilePrivate = .{ x: int }\npub type nom Wrapper(.{ id: int, sub hidden: FilePrivate })\n".to_vec(),
    );
    let checked = Driver.check(&sub_field_ok, Stage::Type);
    assert!(
        checked.result.diagnostics.is_empty(),
        "expected sub-sealed field referencing file-private type to pass, got {:?}",
        checked.result.diagnostics
    );

    // 5. Syntax diagnostics (E0120) and formatter round-trip.
    for bad_syntax in [
        "pub type(pkg) nom Bad\n",
        "pub type(sub) nom Bad(.{ sub x: int })\n",
        "pub type Bad = .{ sub x: int }\n",
        "pub type nom Bad(.{ var sub x: int })\n",
    ] {
        let mut p = VirtualPackage::new(Unit::Lib);
        p.entry = PathBuf::from("pkg/bad.ril");
        p.insert(p.entry.clone(), bad_syntax.as_bytes().to_vec());
        let checked = Driver.check(&p, Stage::Parse);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(Code::E0120)),
            "expected E0120 for `{bad_syntax}`, got {:?}",
            checked.result.diagnostics
        );
    }

    let fmt_src = "pub type(pkg) nom Set<T>([T: ()])\npub linear type(pkg) nom Handle(int)\npub type nom Cursor(.{ data: bytes, sub var pos: int = 0 })\n";
    let source = SourceFile::from_bytes(
        FileId(0),
        PathBuf::from("pkg/types.ril"),
        fmt_src.as_bytes(),
    )
    .map_err(|d| format!("source failed: {d:?}"))?;
    let formatted =
        lang_driver::fmt_tool::format_source(&source, lang_syntax::parser::FileKind::Module)
            .map_err(|d| format!("format failed: {d:?}"))?;
    assert_eq!(formatted, fmt_src);

    // 6. Direct projection on nominal emits E0337 with a safe Fix inserting `._`.
    let mut direct_proj = VirtualPackage::new(Unit::Lib);
    direct_proj.entry = PathBuf::from("pkg/direct.ril");
    direct_proj.insert(
        direct_proj.entry.clone(),
        b"pub type nom User(.{ name: str })\npub fn read(u: User) -> str { u.name }\n".to_vec(),
    );
    let checked = Driver.check(&direct_proj, Stage::Type);
    let diag = checked
        .result
        .diagnostics
        .iter()
        .find(|d| d.code == Some(Code::E0337))
        .ok_or_else(|| format!("expected E0337, got {:?}", checked.result.diagnostics))?;
    assert!(
        diag.fixes().iter().any(|f| {
            f.id == "insert_nominal_raw"
                && f.safety == lang_source::fix::FixSafety::Safe
                && f.edits.iter().any(|e| e.replacement == "._.")
        }),
        "expected safe insert_nominal_raw fix on E0337, got {:?}",
        diag.fixes()
    );

    Ok(())
}

#[test]
fn refined_payloads_report_each_failure_once_across_constructor_and_return_checks() {
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.insert(
        pkg.entry.clone(),
        br#"
use std/random
pub with fn invalid() @with(Random::Entropy) -> () {
    with Random::Entropy::next_bytes = \_ -> Ok(bytes"")
}
pub fn invalid_pair() -> ?(U8, U8) { Some(256, 257) }
"#
        .to_vec(),
    );
    let checked = Driver.check(&pkg, Stage::Type);
    let diagnostics = &checked.result.diagnostics;
    assert_eq!(diagnostics.len(), 3, "{diagnostics:?}");
    assert!(
        diagnostics.iter().all(|d| d.code == Some(Code::E0364)),
        "{diagnostics:?}"
    );
    let spans: std::collections::HashSet<_> =
        diagnostics.iter().filter_map(|d| d.primary).collect();
    assert_eq!(spans.len(), 3, "{diagnostics:?}");
}
