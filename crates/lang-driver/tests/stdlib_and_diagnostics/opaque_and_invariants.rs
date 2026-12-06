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
pub opaque(pkg) type Token(.{ id: int, tag: InternalTag })
pub opaque(pkg) type Port(int) |> Between<1, 65535>
pub opaque(pkg) type Mode {
    Fast
    Slow(int)
}
pub opaque(pkg) linear type Handle(int)
pub sub StrictSub {
    pub opaque type Sealed(int)
}
"#
        .to_vec(),
    );
    same_pkg.insert(
        PathBuf::from("pkg/ops.ril"),
        br#"
use pkg/types::(Token, Port, Mode, Handle, StrictSub)

pub fn make_token(id: int) -> new Token {
    Token::(.{ id, tag: "ok" })
}

pub fn read_token(t: Token) -> int {
    let raw: .{ id: int, tag: str } = t
    assert(raw.id == t::_.id && t.tag == "ok")
    t.id
}

pub fn make_port(n: int |> Between<1, 65535>) -> Port {
    Port::(n)
}

pub fn port_gt_zero(p: Port) -> |> Positive {
    p::_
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
    (Meta::is_opaque(<Token>)
        && !Meta::is_hidden(<Token>)
        && Meta::field_keys(<Token>) == ["id", "tag"]
        && Meta::is_opaque(<Mode>)
        && !Meta::is_hidden(<Mode>)
        && Meta::sum_tags(<Mode>) == ["Fast", "Slow"]
        && Meta::is_opaque(<StrictSub::Sealed>)
        && Meta::is_hidden(<StrictSub::Sealed>))
}
"#
        .to_vec(),
    );
    same_pkg.insert(
        same_pkg.entry.clone(),
        br#"
use pkg/types::Mode
use pkg/ops

fn main() -> () {
    assert(meta Ops::checks())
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
        b"pub opaque(pkg) type Port(int) |> Between<1, 65535>\n".to_vec(),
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
            .any(|d| d.code == Some(Code::E0323)),
        "expected E0323 on invalid opaque(pkg) invariant construction, got {:?}",
        checked.result.diagnostics
    );

    let mut bad_coerce = VirtualPackage::new(Unit::Bin);
    bad_coerce.insert(
        PathBuf::from("pkg/types.ril"),
        b"pub opaque(pkg) type Port(int) |> Between<1, 65535>\n".to_vec(),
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
pub opaque(pkg) type Token(.{ id: int })
pub opaque(pkg) type Mode {
    Fast
    Slow(int)
}
pub fn make_token(id: int) -> new Token { Token::(.{ id }) }
"#;
    for bad_main in [
        "use dep/types\nfn main() -> () { let t = Types::make_token(1); let _ = t::_ }\n",
        "use dep/types::Token\nfn main() -> () { let _ = Token::(.{ id: 1 }) }\n",
        "use dep/types::Mode\nfn main() -> () { let _ = Mode::Fast }\n",
        "use dep/types::Token\nmeta let KEYS = Meta::field_keys(<Token>)\nfn main() -> () {}\n",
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

    // Cross-package Meta::is_opaque is true and Meta::is_hidden is true.
    let mut cross_meta = VirtualPackage::new(Unit::Bin);
    cross_meta.insert(PathBuf::from("dep/types.ril"), dep_src.to_vec());
    cross_meta.insert(
        cross_meta.entry.clone(),
        br#"
use dep/types::(Token, Mode)
fn main() -> () {
    assert(meta Meta::is_opaque(<Token>))
    assert(meta Meta::is_hidden(<Token>))
    assert(meta Meta::is_opaque(<Mode>))
    assert(meta Meta::is_hidden(<Mode>))
    assert(meta Meta::is_opaque(<Set<int>>))
    assert(meta Meta::is_hidden(<Set<int>>))
}
"#
        .to_vec(),
    );
    let checked = Driver.check(&cross_meta, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "expected cross-package Meta::is_opaque/is_hidden to pass, got {:?}",
        checked.result.diagnostics
    );

    // 4. E0910 Interface Consistency: opaque(pkg) cannot wrap file-private types.
    let mut bad_leak = VirtualPackage::new(Unit::Lib);
    bad_leak.entry = PathBuf::from("pkg/types.ril");
    bad_leak.insert(
        bad_leak.entry.clone(),
        b"type FilePrivate = .{ x: int }\npub opaque(pkg) type Leaked(FilePrivate)\n".to_vec(),
    );
    let checked = Driver.check(&bad_leak, Stage::Hir);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0910)),
        "expected E0910 when opaque(pkg) wraps file-private type, got {:?}",
        checked.result.diagnostics
    );

    // 5. Syntax diagnostics (E0120) and formatter round-trip.
    for bad_syntax in [
        "pub opaque(foo) type Bad(int)\n",
        "pub opaque (pkg) type Bad(int)\n",
        "pub opaque(pkg) type Bodyless\n",
        "pub linear opaque(pkg) type Reversed(int)\n",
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

    let fmt_src = "pub opaque(pkg) type Set<T>([T: ()])\npub opaque(pkg) linear type Handle(int)\n";
    let source = SourceFile::from_bytes(
        FileId(0),
        PathBuf::from("pkg/types.ril"),
        fmt_src.as_bytes(),
    )
    .map_err(|d| format!("source failed: {d:?}"))?;
    let formatted = lang_syntax::fmt::format_source(&source, lang_syntax::parser::FileKind::Module)
        .map_err(|d| format!("format failed: {d:?}"))?;
    assert_eq!(formatted, fmt_src);

    Ok(())
}
