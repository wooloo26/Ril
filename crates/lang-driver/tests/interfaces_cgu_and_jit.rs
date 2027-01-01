use std::{fs, process::Command};

use lang_access::iface::Interface;
use lang_driver::{CompileOptions, Compiler, Driver, load_package};
use lang_test::{Stage, Unit, VirtualPackage};

fn bin_package(source: &str) -> VirtualPackage {
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert("pkg/main.ril".into(), source.as_bytes().to_vec());
    pkg
}

fn lib_package(source: &str) -> VirtualPackage {
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.entry = "pkg/lib.ril".into();
    pkg.insert("pkg/lib.ril".into(), source.as_bytes().to_vec());
    pkg
}

#[test]
fn binary_rili_roundtrip_and_tamper_detection() -> Result<(), String> {
    let lib = lib_package(
        "pub fn double(x: int) -> int { x + x }\n\
         pub meta fn scale() -> int { 7 }\n",
    );
    let iface = Driver
        .interface(&lib)
        .map_err(|diags| format!("interface failed: {diags:?}"))?;
    assert_eq!(iface.format_version, 1);
    assert!(!iface.codegen_abi_hash.is_empty());

    let bin = iface.encode().map_err(|e| format!("encode failed: {e}"))?;
    assert!(bin.starts_with(b"RILI\0"), "expected binary RILI envelope");
    let decoded = Interface::decode(&bin).map_err(|e| format!("decode failed: {e}"))?;
    assert_eq!(decoded.abi_hash, iface.abi_hash);
    assert_eq!(decoded.codegen_abi_hash, iface.codegen_abi_hash);

    // Flip a payload byte and verify single-pass SHA-256 header rejects it.
    let mut tampered = bin.clone();
    if let Some(last) = tampered.last_mut() {
        *last ^= 0xFF;
    }
    assert!(
        Interface::decode(&tampered).is_err(),
        "tampered binary .rili must fail checksum verification"
    );

    // JSON wire encoding remains supported for human inspection.
    let json = iface
        .encode_json()
        .map_err(|e| format!("encode_json failed: {e}"))?;
    let from_json = Interface::decode(&json).map_err(|e| format!("decode json failed: {e}"))?;
    assert_eq!(from_json.abi_hash, iface.abi_hash);
    assert_eq!(from_json.codegen_abi_hash, iface.codegen_abi_hash);
    Ok(())
}

#[test]
fn opaque_type_dual_hash_early_cutoff_and_codegen_invalidation() -> Result<(), String> {
    let v1 = lib_package(
        "pub type(sub) nom Token(.{ id: int })\n\
pub fn make(n: int) -> Token { Token::(.{ id: n }) }\n\
pub fn read(t: Token) -> int { t._.id }\n",
    );
    let v2 = lib_package(
        "pub type(sub) nom Token(.{ id: int, tag: str })\n\
pub fn make(n: int) -> Token { Token::(.{ id: n, tag: \"v2\" }) }\n\
pub fn read(t: Token) -> int { t._.id }\n",
    );
    let iface_v1 = Driver
        .interface(&v1)
        .map_err(|d| format!("v1 interface failed: {d:?}"))?;
    let iface_v2 = Driver
        .interface(&v2)
        .map_err(|d| format!("v2 interface failed: {d:?}"))?;

    // Semantic ABI stays identical for downstream type/access early-cutoff.
    assert_eq!(iface_v1.abi_hash, iface_v2.abi_hash);
    // Codegen ABI changes because the underlying opaque representation changed!
    assert_ne!(iface_v1.codegen_abi_hash, iface_v2.codegen_abi_hash);

    let bin_v1 = iface_v1.encode().map_err(|e| e.to_string())?;
    let bin_v2 = iface_v2.encode().map_err(|e| e.to_string())?;

    let consumer_src = b"use dep/lib\npub fn check_it(n: int) -> int { Lib::read(Lib::make(n)) }\n";
    let mut consumer_v1 = VirtualPackage::new(Unit::Lib);
    consumer_v1.entry = "pkg/app.ril".into();
    consumer_v1.insert("pkg/app.ril".into(), consumer_src.to_vec());
    consumer_v1.insert("dep/lib.rili".into(), bin_v1);

    let mut consumer_v2 = VirtualPackage::new(Unit::Lib);
    consumer_v2.entry = "pkg/app.ril".into();
    consumer_v2.insert("pkg/app.ril".into(), consumer_src.to_vec());
    consumer_v2.insert("dep/lib.rili".into(), bin_v2);

    let compiler = Compiler::incremental(CompileOptions::default());
    let r1 = compiler.check(&consumer_v1, Stage::Access);
    assert!(
        r1.result.diagnostics.is_empty(),
        "{:?}",
        r1.result.diagnostics
    );
    compiler.reset_stats();

    let r2 = compiler.check(&consumer_v2, Stage::Access);
    assert!(
        r2.result.diagnostics.is_empty(),
        "{:?}",
        r2.result.diagnostics
    );
    let stats = compiler.stats().ok_or("missing stats")?;
    assert_eq!(
        stats.check_hits, 1,
        "opaque representation edit must hit downstream check cache via abi_hash early-cutoff"
    );
    assert_eq!(stats.type_misses, 0);
    Ok(())
}

#[test]
fn meta_fn_body_edit_invalidates_eval_hash_not_abi_hash() -> Result<(), String> {
    let v1 = lib_package("pub meta fn factor() -> int { 10 }\n");
    let v2 = lib_package("pub meta fn factor() -> int { 20 }\n");
    let i1 = Driver.interface(&v1).map_err(|d| format!("{d:?}"))?;
    let i2 = Driver.interface(&v2).map_err(|d| format!("{d:?}"))?;
    assert_eq!(
        i1.abi_hash, i2.abi_hash,
        "meta fn implementation change must preserve abi_hash"
    );
    assert_ne!(
        i1.eval_hash, i2.eval_hash,
        "meta fn implementation change must invalidate eval_hash"
    );
    Ok(())
}

#[test]
fn canonical_symbols_and_multi_cgu_aot_link_and_run() -> Result<(), String> {
    let src = r#"
use std/io
fn id<T>(x: T) -> T { x }
fn add_one(x: int) -> int { x + 1 }
fn mul_two(x: int) -> int { x * 2 }
fn combine(x: int) -> int {
    let a = id(add_one(x))
    let b = id(mul_two(a))
    let s = id("ok")
    b + len(s)
}
fn main() @io -> () {
    with Io::host()
    let res = combine(20)
    Io::println(String::repr(res))
}
"#;
    let pkg = bin_package(src);
    let mir1 = Driver.lower(&pkg).map_err(|d| format!("{d:?}"))?;
    let mir2 = Driver.lower(&pkg).map_err(|d| format!("{d:?}"))?;
    let syms1: Vec<String> = mir1
        .function_symbols()
        .into_iter()
        .map(str::to_owned)
        .collect();
    let syms2: Vec<String> = mir2
        .function_symbols()
        .into_iter()
        .map(str::to_owned)
        .collect();
    assert_eq!(syms1, syms2, "canonical symbols must be deterministic");
    assert!(
        syms1.iter().all(|s| s.starts_with("fn_")),
        "expected fn_ canonical prefix on all symbols: {syms1:?}"
    );
    assert!(
        syms1.len() >= 5,
        "expected multiple lowered functions for multi-CGU test: {syms1:?}"
    );

    let compiler = Compiler::new(CompileOptions::default());
    let objects = compiler
        .compile_objects(&pkg, 3)
        .map_err(|d| format!("compile_objects failed: {d:?}"))?;
    assert_eq!(objects.len(), 3, "expected 3 distinct CGU object files");

    let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
    let exe = dir.path().join("multi_cgu_bin");
    compiler
        .compile_aot_with_cgus(&pkg, &exe, &[], 3)
        .map_err(|d| format!("3-CGU AOT link failed: {d:?}"))?;

    let out = Command::new(&exe).output().map_err(|e| e.to_string())?;
    assert!(
        out.status.success(),
        "3-CGU binary failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "44");
    Ok(())
}

#[test]
fn in_process_jit_reentrant_execution() -> Result<(), String> {
    let compiler = Compiler::incremental(CompileOptions::default());
    for n in [10, 20, 30] {
        let pkg = bin_package(&format!(
            "use std/test::assert\nfn main() -> () {{\n    let x = {n} + {n}\n    assert(x == {})\n}}\n",
            n * 2
        ));
        let status = compiler
            .execute_jit_in_process(&pkg)
            .map_err(|d| format!("in-process JIT failed for {n}: {d:?}"))?;
        assert_eq!(status, 0);
    }
    Ok(())
}

#[test]
fn ril_toml_manifest_dependency_resolution() -> Result<(), String> {
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let dep_dir = tmp.path().join("mathlib");
    let app_dir = tmp.path().join("app");
    fs::create_dir_all(dep_dir.join("src")).map_err(|e| e.to_string())?;
    fs::create_dir_all(app_dir.join("src")).map_err(|e| e.to_string())?;

    fs::write(
        dep_dir.join("src/calc.ril"),
        "pub fn triple(x: int) -> int { x * 3 }\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        app_dir.join("ril.toml"),
        "[package]\nname = \"app\"\nentry = \"src/main.ril\"\n\n[dependencies]\nmathlib = { path = \"../mathlib\" }\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        app_dir.join("src/main.ril"),
        "use std/test::assert\nuse mathlib/calc\nfn main() -> () {\n    assert(Calc::triple(14) == 42)\n}\n",
    )
    .map_err(|e| e.to_string())?;

    // Load directly from the package directory containing `ril.toml`.
    let pkg = load_package(&app_dir, Unit::Bin)?;
    let status = Compiler::new(CompileOptions::default())
        .execute_jit_in_process(&pkg)
        .map_err(|d| format!("ril.toml app failed: {d:?}"))?;
    assert_eq!(status, 0);
    Ok(())
}

#[test]
fn ril_toml_rejects_cyclic_and_self_package_dependencies() -> Result<(), String> {
    let tmp = tempfile::tempdir().map_err(|e| e.to_string())?;
    let pkg_a = tmp.path().join("pkg_a");
    let pkg_b = tmp.path().join("pkg_b");
    let self_pkg = tmp.path().join("self_pkg");
    fs::create_dir_all(pkg_a.join("src")).map_err(|e| e.to_string())?;
    fs::create_dir_all(pkg_b.join("src")).map_err(|e| e.to_string())?;
    fs::create_dir_all(self_pkg.join("src")).map_err(|e| e.to_string())?;

    fs::write(pkg_a.join("src/main.ril"), "fn main() -> () {}\n").map_err(|e| e.to_string())?;
    fs::write(pkg_b.join("src/lib.ril"), "pub fn v() -> int { 1 }\n").map_err(|e| e.to_string())?;
    fs::write(self_pkg.join("src/main.ril"), "fn main() -> () {}\n").map_err(|e| e.to_string())?;

    // A -> B -> A cycle
    fs::write(
        pkg_a.join("ril.toml"),
        "[package]\nname = \"pkg_a\"\nentry = \"src/main.ril\"\n\n[dependencies]\npkg_b = { path = \"../pkg_b\" }\n",
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        pkg_b.join("ril.toml"),
        "[package]\nname = \"pkg_b\"\nentry = \"src/lib.ril\"\n\n[dependencies]\npkg_a = { path = \"../pkg_a\" }\n",
    )
    .map_err(|e| e.to_string())?;

    let err = load_package(&pkg_a, Unit::Bin)
        .err()
        .ok_or("expected cyclic ril.toml dependency error")?;
    assert!(
        err.contains("cyclic package dependency"),
        "unexpected error: {err}"
    );

    // Self-dependency A -> A
    fs::write(
        self_pkg.join("ril.toml"),
        "[package]\nname = \"self_pkg\"\nentry = \"src/main.ril\"\n\n[dependencies]\nself_pkg = { path = \".\" }\n",
    )
    .map_err(|e| e.to_string())?;
    let self_err = load_package(&self_pkg, Unit::Bin)
        .err()
        .ok_or("expected self ril.toml dependency error")?;
    assert!(
        self_err.contains("cyclic package dependency"),
        "unexpected self-dep error: {self_err}"
    );
    Ok(())
}

#[test]
fn rili_static_proof_variance_and_signature_where_roundtrip() -> Result<(), String> {
    let build_iface = |src: &str| -> Result<Interface, String> {
        let pkg = lib_package(src);
        Driver
            .interface(&pkg)
            .map_err(|diags| format!("interface failed: {diags:?}"))
    };

    // Baseline with parameter proof, return proof, and SignatureWhere followed by another pub fn.
    let base = build_iface(
        r#"
pub fn f(x |> Positive) -> int |> Nat
where
    type LocalTag = int
{
    let _: LocalTag = x
    x
}

pub fn after_where() -> int { 1 }
"#,
    )?;

    // Weakening param proof (`Positive` -> `Nat`) and strengthening return proof (`Nat` -> `Positive`) is compatible.
    let compat = build_iface(
        r#"
pub fn f(x |> Nat) -> int |> Positive
where
    type LocalTag = int
{
    let _: LocalTag = x
    if x == 0 { 1 } else { x }
}

pub fn after_where() -> int { 1 }
"#,
    )?;
    assert!(
        base.compare(&compat).is_empty(),
        "expected compatible variance, got {:?}",
        base.compare(&compat)
    );

    // Gaining GC allocation (`x + 1` on arbitrary-precision `int`) on a previously zero-GC baseline fails `E0552`.
    let gained_gc = build_iface(
        r#"
pub fn f(x |> Nat) -> int |> Positive
where
    type LocalTag = int
{
    let _: LocalTag = x
    x + 1
}

pub fn after_where() -> int { 1 }
"#,
    )?;
    let gc_diags = base.compare(&gained_gc);
    assert!(
        gc_diags
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 when zero-GC function gains GC allocation, got {gc_diags:?}"
    );

    // Strengthening param proof (`Positive` -> `2..`) breaks compatibility (`E0552`).
    let stronger_param = build_iface(
        r#"
pub fn f(x: 2..) -> int |> Nat
where
    type LocalTag = int
{
    let _: LocalTag = x
    x
}

pub fn after_where() -> int { 1 }
"#,
    )?;
    assert!(
        base.compare(&stronger_param)
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 for strengthened param proof"
    );

    // Dropping return proof (`Nat` -> none) breaks compatibility (`E0552`).
    let weaker_ret = build_iface(
        r#"
pub fn f(x |> Positive) -> int
where
    type LocalTag = int
{
    let _: LocalTag = x
    x
}

pub fn after_where() -> int { 1 }
"#,
    )?;
    assert!(
        base.compare(&weaker_ret)
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 for weakened return proof"
    );

    // Separate compilation against the published `.rili` (including `where` followed by `after_where`) succeeds!
    let base_bin = base.encode().map_err(|e| e.to_string())?;
    let mut consumer = bin_package(
        "use dep/lib\nfn main() -> () {\n    let y = Lib::f(3)\n    let _ = macro(bits { integer shift_right 1 {y} })\n    let _ = Lib::after_where()\n}\n",
    );
    consumer.insert("dep/lib.rili".into(), base_bin);
    let checked = Driver.check(&consumer, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "expected separate compilation with .rili proofs to succeed, got {:?}",
        checked.result.diagnostics
    );
    Ok(())
}

#[test]
fn type_invariants_check_rili_equivalence_and_opaque_invariants_stay_sealed() -> Result<(), String>
{
    let build_iface = |src: &str| -> Result<lang_access::iface::Interface, String> {
        let mut pkg = VirtualPackage::new(Unit::Lib);
        pkg.entry = "pkg/lib.ril".into();
        pkg.insert("pkg/lib.ril".into(), src.as_bytes().to_vec());
        Driver.interface(&pkg).map_err(|e| format!("{e:?}"))
    };

    let base = build_iface(
        r#"
pub type nom Port(int) |> Positive
pub type(sub) nom Token(int) |> 1..=100
pub fn make_token() -> Token { Token::(42) }
"#,
    )?;

    // Logically equivalent non-opaque invariant (`Positive` <-> `1..`) AND changing opaque's
    // internal invariant must stay compatible, and opaque change alone must not churn `abi_hash`!
    let equiv = build_iface(
        r#"
pub type nom Port(int) |> 1..
pub type(sub) nom Token(int) |> 1..=200
pub fn make_token() -> Token { Token::(42) }
"#,
    )?;
    assert!(
        base.compare(&equiv).is_empty(),
        "expected equivalent invariant and opaque internal change to be compatible, got {:?}",
        base.compare(&equiv)
    );

    let opaque_only_change = build_iface(
        r#"
pub type nom Port(int) |> Positive
pub type(sub) nom Token(int) |> 1..=200
pub fn make_token() -> Token { Token::(42) }
"#,
    )?;
    assert_eq!(
        base.abi_hash, opaque_only_change.abi_hash,
        "changing an opaque type's internal invariant must not churn abi_hash"
    );

    // Strengthening a non-opaque type invariant (`Positive` -> `2..`) breaks callers constructing `Port::(1)` (`E0552`).
    let stronger = build_iface(
        r#"
pub type nom Port(int) |> 2..
pub type(sub) nom Token(int) |> 1..=100
pub fn make_token() -> Token { Token::(42) }
"#,
    )?;
    assert!(
        base.compare(&stronger)
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 when strengthening non-opaque type invariant"
    );

    // Weakening a non-opaque type invariant (`Positive` -> `Nat`) breaks callers unwrapping `p._` (`E0552`).
    let weaker = build_iface(
        r#"
pub type nom Port(int) |> Nat
pub type(sub) nom Token(int) |> 1..=100
pub fn make_token() -> Token { Token::(42) }
"#,
    )?;
    assert!(
        base.compare(&weaker)
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 when weakening non-opaque type invariant"
    );

    // Separate compilation against `.rili` auto-seeds `Port`'s invariant on consumption and checks construction!
    let base_bin = base.encode().map_err(|e| e.to_string())?;
    let mut consumer_ok = bin_package(
        "use dep/lib\nfn use_port(p: Lib::Port) -> int { 100 / p._ }\nfn main() -> () { let p = Lib::Port::(80); let _ = use_port(p) }\n",
    );
    consumer_ok.insert("dep/lib.rili".into(), base_bin.clone());
    let checked_ok = Driver.check(&consumer_ok, Stage::Access);
    assert!(
        checked_ok.result.diagnostics.is_empty(),
        "expected imported type invariant to auto-seed, got {:?}",
        checked_ok.result.diagnostics
    );

    let mut consumer_bad = bin_package("use dep/lib\nfn main() -> () { let _ = Lib::Port::(0) }\n");
    consumer_bad.insert("dep/lib.rili".into(), base_bin);
    let checked_bad = Driver.check(&consumer_bad, Stage::Access);
    assert!(
        checked_bad
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0364)),
        "expected E0364 for invalid imported type invariant construction, got {:?}",
        checked_bad.result.diagnostics
    );
    Ok(())
}

#[test]
fn first_class_range_refinement_rili_roundtrip_and_compatibility() -> Result<(), String> {
    let build_iface = |src: &str| -> Result<Interface, String> {
        Driver
            .interface(&lib_package(src))
            .map_err(|d| format!("interface failed: {d:?}"))
    };

    let v1 = build_iface(
        r#"
pub type nom Port(1..=65535)
pub fn accept(x |> 1..=10) -> 1..=10 { x }
"#,
    )?;
    // Widening a parameter range (`1..=10` -> `0..=20`) is compatible (contravariant);
    // narrowing a return range (`1..=10` -> `1..=5`) is compatible (covariant).
    let compat = build_iface(
        r#"
pub type nom Port(1..=65535)
pub fn accept(x |> 0..=20) -> 1..=5 {
    if x >= 1 && x <= 5 { x } else { 1 }
}
"#,
    )?;
    let diags = v1.compare(&compat);
    assert!(
        diags.is_empty(),
        "expected range param widening & return narrowing to be compatible, got {diags:?}"
    );

    // Narrowing a parameter range (`1..=10` -> `2..=10`) breaks callers (`E0552`).
    let narrowed_param = build_iface(
        r#"
pub type nom Port(1..=65535)
pub fn accept(x |> 2..=10) -> 1..=10 { x }
"#,
    )?;
    assert!(
        v1.compare(&narrowed_param)
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 when narrowing parameter range"
    );

    // Widening a return range (`1..=10` -> `0..=20`) breaks callers (`E0552`).
    let widened_ret = build_iface(
        r#"
pub type nom Port(1..=65535)
pub fn accept(x |> 1..=10) -> 0..=20 { x }
"#,
    )?;
    assert!(
        v1.compare(&widened_ret)
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0552)),
        "expected E0552 when widening return range"
    );

    // Separate compilation enforces range bounds across `.rili`.
    let bin = v1.encode().map_err(|e| e.to_string())?;
    let mut consumer_ok = bin_package("use dep/lib\nfn main() -> () { let _ = Lib::accept(5) }\n");
    consumer_ok.insert("dep/lib.rili".into(), bin.clone());
    let ok = Driver.check(&consumer_ok, Stage::Access);
    assert!(
        ok.result.diagnostics.is_empty(),
        "{:?}",
        ok.result.diagnostics
    );

    let mut consumer_bad =
        bin_package("use dep/lib\nfn main() -> () { let _ = Lib::accept(99) }\n");
    consumer_bad.insert("dep/lib.rili".into(), bin);
    let bad = Driver.check(&consumer_bad, Stage::Access);
    assert!(
        bad.result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0364)),
        "expected E0364 for out-of-range arg across .rili, got {:?}",
        bad.result.diagnostics
    );
    Ok(())
}

#[test]
fn higher_order_in_and_combinator_proofs_roundtrip_via_rili() -> Result<(), String> {
    let lib = lib_package(
        r#"
use std/core::Not
pub fn bounded(n: int, x |> in(0..n)) -> int |> in(Nat) { x }
pub fn outside(x |> Not<0..10>) -> int { x }
"#,
    );
    let iface = Driver
        .interface(&lib)
        .map_err(|diags| format!("unexpected lib diagnostics: {diags:?}"))?;
    let bin = iface.encode().map_err(|e| e.to_string())?;

    let mut ok_pkg = bin_package(
        r#"
use dep/lib
fn main() -> () {
    let y = Lib::bounded(5, 2)
    let _ = macro(bits { integer shift_right 1 {y} })
    let _ = Lib::outside(12)
}
"#,
    );
    ok_pkg.insert("dep/lib.rili".into(), bin.clone());
    let ok = Driver.check(&ok_pkg, Stage::Access);
    assert!(
        ok.result.diagnostics.is_empty(),
        "expected .rili consumer to pass, got {:?}",
        ok.result.diagnostics
    );

    let mut bad_pkg = bin_package(
        r#"
use dep/lib
fn main() -> () {
    let _ = Lib::outside(5)
}
"#,
    );
    bad_pkg.insert("dep/lib.rili".into(), bin);
    let bad = Driver.check(&bad_pkg, Stage::Access);
    assert!(
        bad.result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0364)),
        "expected E0364 for Not<0..10> violation across .rili, got {:?}",
        bad.result.diagnostics
    );
    Ok(())
}

#[test]
fn rili_triple_hash_separates_abi_and_eval_and_embeds_pub_resources() -> Result<(), String> {
    let mut lib_v1 = lib_package(
        r#"
pub meta let GREETING = Meta::embed_text("assets/greeting.txt")
meta let HIDDEN = Meta::embed_text("assets/private.txt")
pub meta fn factor() -> int { 2 }
pub fn runtime_api(x: int) -> int { x + len(HIDDEN) }
"#,
    );
    lib_v1.allow_resources = true;
    lib_v1.resources.insert(
        ("pkg".into(), "assets/greeting.txt".into()),
        b"hello".to_vec().into(),
    );
    lib_v1.resources.insert(
        ("pkg".into(), "assets/private.txt".into()),
        b"secret".to_vec().into(),
    );

    let iface_v1 = Driver
        .interface(&lib_v1)
        .map_err(|diags| format!("unexpected lib_v1 diagnostics: {diags:?}"))?;
    assert!(
        !iface_v1.blobs.is_empty(),
        "expected pub resource blob in .rili"
    );
    assert_eq!(
        iface_v1.blobs.len(),
        1,
        "private resource blob must not be emitted into .rili"
    );
    let decl_src = iface_v1
        .modules
        .values()
        .next()
        .ok_or("missing module source")?;
    assert!(
        decl_src.contains("\"blob:"),
        "expected pathless blob URI in .rili modules, got:\n{decl_src}"
    );
    assert!(
        !decl_src.contains("assets/greeting.txt") && !decl_src.contains("HIDDEN"),
        "source paths and private resources must be stripped from .rili, got:\n{decl_src}"
    );

    // Changing only `pub meta fn factor()` body must change `eval_hash` and `eval_items["factor"]`,
    // while keeping `abi_hash` identical (no false ABI break).
    let mut lib_v2 = lib_package(
        r#"
pub meta let GREETING = Meta::embed_text("assets/greeting.txt")
meta let HIDDEN = Meta::embed_text("assets/private.txt")
pub meta fn factor() -> int { 3 }
pub fn runtime_api(x: int) -> int { x + len(HIDDEN) }
"#,
    );
    lib_v2.allow_resources = true;
    lib_v2.resources.insert(
        ("pkg".into(), "assets/greeting.txt".into()),
        b"hello".to_vec().into(),
    );
    lib_v2.resources.insert(
        ("pkg".into(), "assets/private.txt".into()),
        b"secret".to_vec().into(),
    );

    let iface_v2 = Driver
        .interface(&lib_v2)
        .map_err(|diags| format!("unexpected lib_v2 diagnostics: {diags:?}"))?;
    assert_eq!(
        iface_v1.abi_hash, iface_v2.abi_hash,
        "editing pub meta fn body must not change abi_hash"
    );
    assert_ne!(
        iface_v1.eval_hash, iface_v2.eval_hash,
        "editing pub meta fn body must change eval_hash"
    );
    let factor_v1 = iface_v1
        .eval_items
        .iter()
        .find(|(k, _)| k.ends_with("::factor") || k.as_str() == "factor")
        .map(|(_, v)| v.as_str());
    let factor_v2 = iface_v2
        .eval_items
        .iter()
        .find(|(k, _)| k.ends_with("::factor") || k.as_str() == "factor")
        .map(|(_, v)| v.as_str());
    assert!(
        factor_v1.is_some() && factor_v1 != factor_v2,
        "eval_items must track per-item eval closure digest: v1={factor_v1:?}, v2={factor_v2:?}"
    );

    // Downstream consumer importing the .rili resolves `Lib::GREETING` purely from the embedded blob table.
    let bin = iface_v2.encode().map_err(|e| e.to_string())?;
    let mut consumer = bin_package(
        r#"
use std/test::assert
use dep/lib
meta let TOTAL_LEN = Lib::factor() + len(Lib::GREETING)
fn main() -> () {
    assert(TOTAL_LEN == 8)
    assert(Lib::GREETING == "hello")
}
"#,
    );
    consumer.insert("dep/lib.rili".into(), bin);
    let checked = Driver.check(&consumer, Stage::Access);
    assert!(
        checked.result.diagnostics.is_empty(),
        "expected .rili consumer with blob resource to check cleanly, got {:?}",
        checked.result.diagnostics
    );
    Ok(())
}

#[test]
fn rili_preserves_conditional_and_stored_panic_dependencies() -> Result<(), String> {
    let source = r#"
pub type(sub) nom Lib(fn() -> int)
pub fn delay(f: fn() -> int) -> Lib { Lib::(f) }
pub fn map(v: Lib, f: fn(int) -> int) -> Lib { Lib::(\-> f(v._())) }
pub fn force(v: Lib) -> int { v._() }
pub fn cleanup(v: Lib) -> () { defer { let _ = v._() } }
pub fn pure() -> Lib { Lib::(\-> 42) }
pub fn dangerous() -> Lib { Lib::(\-> panic("later")) }
"#;
    let iface = Driver
        .interface(&lib_package(source))
        .map_err(|e| format!("{e:?}"))?;
    let wire = iface.encode().map_err(|e| e.to_string())?;
    let check = |body: &str| {
        let mut consumer = bin_package(&format!(
            "use dep/lib as Task\nfn main() @no(panic) -> () {{ {body} }}\n"
        ));
        consumer.insert("dep/lib.rili".into(), wire.clone());
        Driver.check(&consumer, Stage::Access).result.diagnostics
    };
    for body in [
        "let task: Task = Task::pure(); let _ = Task::force(task)",
        "let _ = Task::delay(\\-> 7) |> Task::map(\\n -> n + 1) |> Task::force()",
        "let _ = Task::dangerous()",
        "Task::cleanup(Task::pure())",
        "let _ = Task::pure() |> Task::map(\\_ -> panic(\"lazy\"))",
    ] {
        let diagnostics = check(body);
        assert!(diagnostics.is_empty(), "{body} produced {diagnostics:?}");
    }
    for body in [
        "let _ = Task::force(Task::dangerous())",
        "let _ = Task::delay(\\-> panic(\"producer\")) |> Task::map(\\n -> n + 1) |> Task::force()",
        "let _ = Task::pure() |> Task::map(\\_ -> panic(\"map\")) |> Task::force()",
    ] {
        let diagnostics = check(body);
        assert!(
            diagnostics
                .iter()
                .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
            "{body} produced {diagnostics:?}"
        );
    }
    let mut cleanup =
        bin_package("use dep/lib\nfn main() -> () { Lib::cleanup(Lib::dangerous()) }\n");
    cleanup.insert("dep/lib.rili".into(), wire);
    let diagnostics = Driver.check(&cleanup, Stage::Access).result.diagnostics;
    assert!(
        diagnostics
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
        "cleanup must reject a stored panicking callback, got {diagnostics:?}"
    );
    Ok(())
}

#[test]
fn rili_exports_generic_key_constraints_without_opening_sealed_types() -> Result<(), String> {
    let library = lib_package(
        r#"
pub type(sub) nom Wrap<T>(T)
pub type(sub) nom Store<K, V>([K: V])
pub fn put<K, V>(k: K, v: V) -> int {
    let mut m: [K: V] = [:]
    m[k] = v
    len(ref m)
}
pub fn forwarded<T>(x: T) -> int { put(x, 42) }
"#,
    );
    let iface = Driver.interface(&library).map_err(|e| format!("{e:?}"))?;
    let wire = iface.encode().map_err(|e| e.to_string())?;
    let check = |body: &str| {
        let mut consumer = VirtualPackage::new(Unit::Lib);
        consumer.entry = "pkg/app.ril".into();
        consumer.insert(
            "pkg/app.ril".into(),
            format!("use dep/lib\n{body}\n").into_bytes(),
        );
        consumer.insert("dep/lib.rili".into(), wire.clone());
        Driver.check(&consumer, Stage::Type).result.diagnostics
    };
    for good in [
        "fn f() -> int { Lib::put(1, 1.0) }",
        "fn f(x: Lib::Store<int, f64>) -> () {}",
        "type Good = [Lib::Wrap<int>: int]",
    ] {
        let errors = check(good);
        assert!(errors.is_empty(), "{good} produced {errors:?}");
    }
    for bad in [
        "fn f() -> int { Lib::forwarded<f64>(1.0) }",
        "fn f(x: Lib::Store<f32, int>) -> () {}",
        "type Bad = [Lib::Wrap<f64>: int]",
    ] {
        let errors = check(bad);
        assert!(
            errors
                .iter()
                .any(|d| d.code == Some(lang_source::diag::Code::E0328)),
            "{bad} produced {errors:?}"
        );
    }
    Ok(())
}

#[test]
fn nested_length_proofs_survive_separate_compilation() -> Result<(), String> {
    let library = lib_package(
        r#"
pub fn copy(xs: []int) -> new []int |> LenEquals<Len<xs>> { xs[..] }
pub fn equal(xs: []int, ys: []int |> LenEquals<Len<xs>>) -> int { len(ys) }
"#,
    );
    let iface = Driver.interface(&library).map_err(|e| format!("{e:?}"))?;
    let bytes = iface.encode().map_err(|e| e.to_string())?;
    let check = |source: &str| {
        let mut consumer = VirtualPackage::new(Unit::Lib);
        consumer.entry = "pkg/consumer.ril".into();
        consumer.insert(
            "pkg/consumer.ril".into(),
            format!("use dep/lib\n{source}\n").into_bytes(),
        );
        consumer.insert("dep/lib.rili".into(), bytes.clone());
        Driver.check(&consumer, Stage::Type).result.diagnostics
    };
    let good = check(
        r#"
pub fn duplicate(xs: []int) -> new []int |> SameLen<xs> { Lib::copy(xs) }
pub fn forwarded(xs: []int) -> int { Lib::equal(xs, Lib::copy(xs)) }
"#,
    );
    assert!(good.is_empty(), "{good:?}");
    for source in [
        "pub fn unequal() -> int { Lib::equal([1], []) }",
        "pub fn wrong(xs: []int) -> new []int |> LenEquals<0> { Lib::copy(xs) }",
    ] {
        let errors = check(source);
        assert!(
            errors
                .iter()
                .any(|d| d.code == Some(lang_source::diag::Code::E0364)),
            "{source} produced {errors:?}"
        );
    }
    Ok(())
}

#[test]
fn generic_arithmetic_constraints_survive_separate_compilation() -> Result<(), String> {
    let library = lib_package(
        r#"
pub fn negate<T: int>(x: T) -> T { -x }
pub fn forward<T: int>(x: T) -> T { negate(x) }
pub fn identity<T: int>(x: T) -> T { x }
"#,
    );
    let iface = Driver.interface(&library).map_err(|e| format!("{e:?}"))?;
    let bytes = iface.encode().map_err(|e| e.to_string())?;
    let check = |source: &str| {
        let mut consumer = VirtualPackage::new(Unit::Lib);
        consumer.entry = "pkg/consumer.ril".into();
        consumer.insert(
            "pkg/consumer.ril".into(),
            format!("use dep/lib\n{source}\n").into_bytes(),
        );
        consumer.insert("dep/lib.rili".into(), bytes.clone());
        Driver.check(&consumer, Stage::Type).result.diagnostics
    };
    let good = check(
        "pub fn ok(x: U8) -> int { let y = Lib::forward(x); y }\npub fn same(x: U8) -> U8 { Lib::identity<U8>(x) }",
    );
    assert!(good.is_empty(), "{good:?}");
    let errors = check("pub fn bad(x: U8) -> U8 { Lib::forward<U8>(x) }");
    assert!(
        errors
            .iter()
            .any(|d| d.code == Some(lang_source::diag::Code::E0306)),
        "{errors:?}"
    );
    Ok(())
}

#[test]
fn rili_keeps_suspension_and_resumption_distinct() -> Result<(), String> {
    let lib = lib_package(
        r#"
pub eff Pause<T> { fn pause(n: T) @ctl -> () }
pub type sum Step { Waiting(Ctl<fn() -> Step>); Done }
pub fn start<T>(action: fn() @Pause<T> -> ()) -> Step {
    let first: Step = {
        with @ctl Pause<T>::pause = \_, k -> Step::Waiting(k)
        action()
        Step::Done
    }
    first
}
pub fn close(step: Step) -> () {
    if let Step::Waiting(k) = step { Ctl::unwind(k) }
}
pub fn resume(step: Step) -> Step {
    match step {
        Step::Waiting(k) -> Ctl::resume(k)
        Step::Done -> Step::Done
    }
}
"#,
    );
    let wire = Driver
        .interface(&lib)
        .map_err(|e| format!("{e:?}"))?
        .encode()
        .map_err(|e| e.to_string())?;
    let check = |body: &str| {
        let mut consumer = bin_package(&format!(
            r#"use dep/lib as Tasks
fn action() @Tasks::Pause<int> -> () {{
    Tasks::Pause<int>::pause(42)
    panic("resumed")
}}
fn main() @no(panic) -> () {{ {body} }}
"#
        ));
        consumer.insert("dep/lib.rili".into(), wire.clone());
        Driver.check(&consumer, Stage::Access).result.diagnostics
    };
    let good = check("Tasks::close(Tasks::start<int>(action))");
    assert!(good.is_empty(), "{good:?}");
    for bad in [
        "Tasks::close(Tasks::resume(Tasks::start<int>(action)))",
        r#"Tasks::close(Tasks::start<int>(\-> panic("before")))"#,
    ] {
        let errors = check(bad);
        assert!(
            errors
                .iter()
                .any(|d| d.code == Some(lang_source::diag::Code::E0628)),
            "{bad} produced {errors:?}"
        );
    }
    Ok(())
}

#[test]
fn imported_effect_row_arguments_require_the_same_handlers_as_source() -> Result<(), String> {
    let source = r#"
pub fn run<@E>(f: fn() @E -> int) @E -> int { f() }
pub fn resume<@E>(k: Ctl<fn() @E -> ()>) @E -> () { Ctl::resume(k) }
"#;
    let wire = Driver
        .interface(&lib_package(source))
        .map_err(|e| format!("{e:?}"))?
        .encode()
        .map_err(|e| e.to_string())?;
    for (body, expected) in [
        (
            r#"fn main() -> () { let _ = Lib::run<@Input>(\-> Input::read()) }"#,
            Some("E0612"),
        ),
        (
            r#"fn main() -> () { with Input::read = \-> 42; let _ = Lib::run<@Input>(\-> Input::read()) }"#,
            None,
        ),
        (
            r#"fn main() @no(io) -> () { let _ = Lib::run<@io>(\-> { with Io::host(); Io::println("hello"); 1 }) }"#,
            Some("E0628"),
        ),
        (
            "fn relay<@E>(f: fn() @E -> int) -> int { Lib::run<@E>(f) }\nfn main() -> () {}",
            Some("E0612"),
        ),
        (
            "fn go(k: Ctl<fn() @io -> ()>) @no(io) -> () { Lib::resume<@io>(k) }\nfn main() -> () {}",
            Some("E0628"),
        ),
    ] {
        let entry = format!("use dep/lib\nuse std/io\neff Input {{ fn read() -> int }}\n{body}\n");
        for (path, contents) in [
            ("dep/lib.ril", source.as_bytes()),
            ("dep/lib.rili", &wire[..]),
        ] {
            let mut client = bin_package(&entry);
            client.insert(path.into(), contents.to_vec());
            let errors = Driver.check(&client, Stage::Access).result.diagnostics;
            if let Some(code) = expected {
                assert!(
                    errors
                        .iter()
                        .any(|d| d.code.is_some_and(|c| c.as_str() == code)),
                    "{path} {body}: {errors:?}"
                );
            } else {
                assert!(errors.is_empty(), "{path} {body}: {errors:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn installed_handlers_remain_distinct_across_imports() -> Result<(), String> {
    let source = r#"
pub eff Input<T> { fn read() -> int }
pub with fn install() @with(Input<int>) @with(Input<bool>) -> () {
    with Input<int>::read = \-> 7
    with Input<bool>::read = \-> panic("only bool")
}
"#;
    let wire = Driver
        .interface(&lib_package(source))
        .map_err(|e| format!("{e:?}"))?
        .encode()
        .map_err(|e| e.to_string())?;
    for (ty, fails) in [("int", false), ("bool", true)] {
        let entry = format!(
            "use dep/lib as Streams\nfn main() @no(panic) -> () {{ with Streams::install(); let _ = Streams::Input<{ty}>::read() }}\n"
        );
        for (path, contents) in [
            ("dep/lib.ril", source.as_bytes()),
            ("dep/lib.rili", &wire[..]),
        ] {
            let mut client = bin_package(&entry);
            client.insert(path.into(), contents.to_vec());
            let errors = Driver.check(&client, Stage::Access).result.diagnostics;
            assert_eq!(errors.is_empty(), !fails, "{ty} {path}: {errors:?}");
            assert!(
                errors
                    .iter()
                    .all(|d| d.code == Some(lang_source::diag::Code::E0628)),
                "{errors:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn cleanup_effect_rows_preserve_direct_projection_across_interfaces() -> Result<(), String> {
    let source = r#"
pub fn close<@E>(k: Ctl<fn() @E -> ()>) @E -> () { Ctl::unwind(k) }
pub fn relay<@E>(k: Ctl<fn() @E -> ()>) @E -> () { close(k) }
pub fn resume<@E>(k: Ctl<fn() @E -> ()>) @E -> () { Ctl::resume(k) }
"#;
    let interface = Driver
        .interface(&lib_package(source))
        .map_err(|e| format!("{e:?}"))?;
    let wire = interface.encode().map_err(|e| e.to_string())?;
    for (body, expected) in [
        (
            "fn stop(k: Ctl<fn() @Port -> ()>) -> () { with Port::flush = \\-> (); defer Lib::relay(k) }",
            None,
        ),
        (
            "fn stop(k: Ctl<fn() @Port -> ()>) -> () { defer Lib::close(k) }",
            Some("E0612"),
        ),
        (
            "fn stop(k: Ctl<fn() @Port -> ()>) -> () { with Port::flush = \\-> (); defer Lib::resume(k) }",
            Some("E0616"),
        ),
        (
            "fn stop(k: Ctl<fn() @io -> ()>) @no(io) -> () { Lib::relay(k) }",
            Some("E0628"),
        ),
    ] {
        let entry = format!(
            "use dep/lib\neff Port {{ fn flush() -> (); fn wait() @ctl -> () }}\n{body}\nfn main() -> () {{}}\n"
        );
        for (path, bytes) in [
            ("dep/lib.ril", source.as_bytes()),
            ("dep/lib.rili", wire.as_slice()),
        ] {
            let mut client = bin_package(&entry);
            client.insert(path.into(), bytes.to_vec());
            let errors = Driver.check(&client, Stage::Access).result.diagnostics;
            if let Some(code) = expected {
                assert!(
                    errors
                        .iter()
                        .any(|d| d.code.is_some_and(|c| c.as_str() == code)),
                    "{path} {body}: {errors:?}"
                );
            } else {
                assert!(errors.is_empty(), "{path} {body}: {errors:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn qualified_sum_constructors_keep_identity_and_sealing_through_interfaces() -> Result<(), String> {
    for (visibility, blocked) in [("", false), ("(sub)", true), ("(pkg)", true)] {
        let source = format!(
            "pub type{visibility} sum Lib<T> {{ Value(T); Empty }}\npub fn version() -> int {{ 1 }}\n"
        );
        let wire = Driver
            .interface(&lib_package(&source))
            .map_err(|e| format!("{e:?}"))?
            .encode()
            .map_err(|e| e.to_string())?;
        for (path, data) in [
            ("dep/lib.ril", source.as_bytes()),
            ("dep/lib.rili", wire.as_slice()),
        ] {
            for value in [r#"Box<int>::Value(1)"#, r#"Box<int>::["Value"](1)"#] {
                let mut client = bin_package(&format!(
                    "use dep/lib as Box\nfn main() -> () {{ let x: Box<int> = {value}; let _ = Box::version() }}\n"
                ));
                client.insert(path.into(), data.to_vec());
                let errors = Driver.check(&client, Stage::Access).result.diagnostics;
                if blocked {
                    // An opaque binary interface does not publish constructor names.
                    let expected = if path.ends_with(".rili") {
                        lang_source::diag::Code::E0209
                    } else {
                        lang_source::diag::Code::E0308
                    };
                    assert!(
                        errors.iter().any(|e| e.code == Some(expected)),
                        "{path} {value} {visibility} produced {errors:?}"
                    );
                } else {
                    assert!(errors.is_empty(), "{path} {value} produced {errors:?}");
                }
            }
        }
    }
    Ok(())
}

fn check_imported_cases(source: &str, cases: &[(&str, Option<&str>)]) -> Result<(), String> {
    let wire = Driver
        .interface(&lib_package(source))
        .map_err(|e| format!("{e:?}"))?
        .encode()
        .map_err(|e| e.to_string())?;
    for &(body, expected) in cases {
        let entry = format!("use dep/lib\n{body}\nfn main() -> () {{}}\n");
        let mut original = None;
        for (path, contents) in [
            ("dep/lib.ril", source.as_bytes()),
            ("dep/lib.rili", &wire[..]),
        ] {
            let mut client = bin_package(&entry);
            client.insert(path.into(), contents.to_vec());
            let errors = Driver.check(&client, Stage::Access).result.diagnostics;
            let mut codes = errors
                .iter()
                .filter_map(|d| d.code.map(|code| code.as_str()))
                .collect::<Vec<_>>();
            codes.sort_unstable();
            if let Some(baseline) = original.replace(codes.clone()) {
                assert_eq!(codes, baseline, "{path} {body}: {errors:?}");
            }
            if let Some(code) = expected {
                assert!(
                    errors
                        .iter()
                        .any(|d| d.code.is_some_and(|c| c.as_str() == code)),
                    "{path} {body}: {errors:?}"
                );
            } else {
                assert!(errors.is_empty(), "{path} {body}: {errors:?}");
            }
        }
    }
    Ok(())
}

#[test]
fn imported_conditional_effects_use_formal_positions() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Read { fn get() -> int }
pub fn read(n: U62) @Read -> int { if n <= 1 { return 0 }; Read::get() }
pub fn run<@E>(n: U62, f: fn() @E -> int) @E -> int { if n > 1 { f() } else { 0 } }
pub fn opened(n: U62, f: fn() @.. -> int) -> int { if n > 1 { f() } else { 0 } }
pub fn inactive(n: 0..=1, f: fn() @.. -> int) -> int { if n > 1 { f() } else { 0 } }
"#,
        &[
            (
                r#"fn test() @no(Lib::Read) -> int { Lib::inactive(1, \-> Lib::Read::get()) }"#,
                None,
            ),
            (
                r#"fn test(n: 0..=1) @no(Lib::Read) -> int { Lib::read(n) }"#,
                None,
            ),
            (
                r#"fn test(n: U62) @no(Lib::Read) -> int { Lib::read(n) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(Lib::Read) -> int { Lib::run(1, \-> Lib::Read::get()) }"#,
                None,
            ),
            (
                r#"fn test() @no(Lib::Read) -> int { Lib::run(2, \-> Lib::Read::get()) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(Lib::Read) -> int { Lib::opened(1, \-> Lib::Read::get()) }"#,
                None,
            ),
            (
                r#"fn test() @no(Lib::Read) -> int { Lib::opened(2, \-> Lib::Read::get()) }"#,
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_conditional_rows_distinguish_cleanup_from_resumption() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Pause { fn stop() @ctl -> () }
pub fn use_it<@E>(run: bool, k: Ctl<fn() @E -> ()>) @E -> () {
    if run { Ctl::resume(k) } else { Ctl::unwind(k) }
}
"#,
        &[
            (
                "fn test(k: Ctl<fn() @Lib::Pause -> ()>) @no(Lib::Pause) -> () { Lib::use_it<@Lib::Pause>(false, k) }",
                None,
            ),
            (
                "fn test(k: Ctl<fn() @Lib::Pause -> ()>) @no(Lib::Pause) -> () { Lib::use_it<@Lib::Pause>(true, k) }",
                Some("E0628"),
            ),
            (
                "fn test(k: Ctl<fn() @io -> ()>) @no(io) -> () { Lib::use_it<@io>(false, k) }",
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_behavior_guards_cover_all_inputs_and_implicit_kinds() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Pause { fn park() @ctl -> () }
pub fn activate<@E>(run: bool, f: fn() @E -> ()) @E -> () { if run { f() } }
pub type(sub) nom Job(fn() -> int)
pub fn wrap(f: fn() -> int) -> Job { Job::(f) }
pub fn force(n: U62, j: Job) -> int { if n <= 1 { return 0 }; j._() }
pub fn run(n: U62) -> int { if n > 1 { panic("now") }; 0 }
pub fn returned(n: U62) -> fn() -> int { \-> if n <= 1 { 42 } else { panic("later") } }
pub fn cancel(k: Ctl<fn() -> ()>) -> () { Ctl::unwind(k) }
pub fn spin(flag:bool) -> () { if flag { spin(flag) } }
"#,
        &[
            (
                "fn test(f: fn() @Lib::Pause -> ()) @no(alloc, ctl, panic, abort, block, diverge, Lib::Pause) -> () { Lib::activate(false, f) }",
                None,
            ),
            (
                "fn test(f: fn() @Lib::Pause -> ()) @Lib::Pause @no(ctl) -> () { Lib::activate(true, f) }",
                Some("E0628"),
            ),
            (
                "fn test(j: Lib::Job, n: 0..=1) @no(alloc, ctl, panic, abort, block, diverge) -> int { Lib::force(n, j) }",
                None,
            ),
            (
                "fn test(j: Lib::Job) @no(block) -> int { Lib::force(2, j) }",
                Some("E0628"),
            ),
            (
                "fn test(j: Lib::Job) @no(alloc) -> int { Lib::force(2, j) }",
                Some("E0628"),
            ),
            (
                "fn test(j: Lib::Job) @no(gc) -> int { Lib::force(2, j) }",
                Some("E0628"),
            ),
            ("fn test() @no(panic) -> int { Lib::run(1) }", None),
            ("fn test() @no(panic) -> int { Lib::run(2) }", Some("E0628")),
            (
                "fn test() @no(panic) -> int { let f = Lib::returned(1); f() }",
                None,
            ),
            (
                "fn test() @no(panic) -> int { let f = Lib::returned(2); f() }",
                Some("E0628"),
            ),
            (
                "fn test(k: Ctl<fn() -> ()>) @no(panic, ctl) -> () { Lib::cancel(k) }",
                None,
            ),
            (
                "fn test(k: Ctl<fn() -> ()>) @no(block) -> () { Lib::cancel(k) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(abort, diverge) -> () { Lib::spin(false) }",
                None,
            ),
            (
                "fn test() @no(abort) -> () { Lib::spin(true) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(diverge) -> () { Lib::spin(true) }",
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_handler_behavior_follows_the_callback_and_captures() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Ask { fn get() -> int }
pub fn installed(f: fn() -> int, body: fn() @Ask -> int) -> int {
    with Ask::get = \-> f()
    body()
}
pub fn direct(f: fn() -> int) -> int {
    with Ask::get = f
    Ask::get()
}
"#,
        &[
            (
                r#"fn test() @no(alloc, block, panic) -> int { Lib::installed(\-> 0, \-> Lib::Ask::get()) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { Lib::installed(\-> panic("not called"), \-> 0) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { Lib::installed(\-> panic("called"), \-> Lib::Ask::get()) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(panic) -> int { Lib::direct(\-> 0) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { Lib::direct(\-> panic("called")) }"#,
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_callback_arguments_use_caller_snapshots() -> Result<(), String> {
    check_imported_cases(
        r#"
pub fn action(n: int) -> int { if n > 1 { panic("active") }; n }
pub fn invoke(n: int, f: fn(int) -> int) -> int { f(n + 1) }
pub fn delay(n: int, f: fn(int) -> int) -> fn() -> int { \-> f(n) }
pub fn guard(r: .{ limit: int }) -> int { if r.limit > 1 { panic("active") }; 0 }
pub fn ready(n:int) -> fn(int) -> int { \k -> if k>n { panic("active") } else { k } }
pub fn wrap(n:int) -> .{ run: fn() -> int } { .{ run: \-> if n>1 { panic("active") } else { 0 } } }
"#,
        &[
            (
                "fn test() @no(panic) -> int { let f = Lib::ready(1); f(1) }",
                None,
            ),
            (
                "fn test() @no(panic) -> int { let f = Lib::ready(1); f(2) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(panic) -> int { let r = Lib::wrap(1); r.run() }",
                None,
            ),
            (
                "fn test() @no(panic) -> int { let r = Lib::wrap(2); r.run() }",
                Some("E0628"),
            ),
            (
                "fn test() @no(panic) -> int { Lib::invoke(0, Lib::action) }",
                None,
            ),
            (
                "fn test() @no(panic) -> int { Lib::invoke(1, Lib::action) }",
                Some("E0628"),
            ),
            (
                "fn test(n: int) @no(panic) -> int { Lib::invoke(n, Lib::action) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(panic) -> int { let f = Lib::delay(1, Lib::action); f() }",
                None,
            ),
            (
                "fn test() @no(panic) -> int { let f = Lib::delay(2, Lib::action); f() }",
                Some("E0628"),
            ),
            (
                "fn test() @no(panic) -> int { Lib::guard(.{ limit: 1 }) }",
                None,
            ),
            (
                "fn test() @no(panic) -> int { Lib::guard(.{ limit: 2 }) }",
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_row_activations_compose_with_callback_preconditions() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Hit { fn get() -> int }
pub fn action(x:int) @Hit -> int { if x > 0 { Hit::get() } else { 0 } }
pub fn invoke<@E>(n: int, f: fn(int) @E -> int) @E -> int { f(n) }
pub fn indirect<@E>(n: int, f: fn(int) @E -> int) @E -> int { invoke(n + 1, f) }
pub fn opened(n: int, f: fn(int) @.. -> int) -> int { f(n) }
pub fn direct(n: int, f: fn(int) @Hit -> int) @Hit -> int { f(n) }
"#,
        &[
            (
                "fn test() @no(Lib::Hit) -> int { Lib::indirect(-1, Lib::action) }",
                None,
            ),
            (
                "fn test() @no(Lib::Hit) -> int { Lib::indirect(0, Lib::action) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(Lib::Hit) -> int { Lib::direct(0, Lib::action) }",
                None,
            ),
            (
                "fn test() @no(Lib::Hit) -> int { Lib::direct(1, Lib::action) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(Lib::Hit) -> int { Lib::opened(0, Lib::action) }",
                None,
            ),
            (
                "fn test() @no(Lib::Hit) -> int { Lib::opened(1, Lib::action) }",
                Some("E0628"),
            ),
            (
                "fn test(n: int) @no(Lib::Hit) -> int { Lib::opened(n, Lib::action) }",
                Some("E0628"),
            ),
            (
                r#"fn test() @no(panic) -> int { with Lib::Hit::get = \-> panic("unreachable"); Lib::invoke(0, Lib::action) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { with Lib::Hit::get = \-> panic("active"); Lib::invoke(1, Lib::action) }"#,
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_invocations_retain_callback_arguments_and_recursive_edges() -> Result<(), String> {
    check_imported_cases(
        r#"
pub fn relay(f: fn(fn() -> int) -> int, g: fn() -> int) -> int { f(g) }
pub fn apply(g: fn() -> int) -> int { g() }
pub fn maybe(on: bool, f: fn() -> int) -> int { if on { f() } else { 42 } }
pub fn strict(on: bool, f: fn() @no(all) -> int) -> int { if on { f() } else { 0 } }
pub fn delay(f: fn() @no(all) -> int) -> fn() @no(all) -> int { f }
"#,
        &[
            (
                "fn test() @no(all) -> int { Lib::strict(false, test) }",
                None,
            ),
            (
                "fn test() @no(all) -> int { Lib::strict(true, test) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(diverge) -> int { let f=Lib::delay(test); f() }",
                Some("E0628"),
            ),
            (
                r#"fn test() @no(panic, abort, diverge) -> int { Lib::relay(Lib::apply, \-> 42) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { Lib::relay(Lib::apply, \-> panic("active")) }"#,
                Some("E0628"),
            ),
            (
                "fn test() @no(abort, diverge) -> int { Lib::maybe(false, test) }",
                None,
            ),
            (
                "fn test() @no(diverge) -> int { Lib::maybe(true, test) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(abort) -> int { Lib::apply(test) }",
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_actions_preserve_suspension_and_cleanup_phases() -> Result<(), String> {
    check_imported_cases(
        r#"
use std/io
pub eff Stop { fn pause() @ctl -> () }
pub eff Signal { fn mark() -> () }
pub type sum State<@E> {
    Waiting(Ctl<fn() @E -> State<@E>>)
    End
}
pub fn begin<@E>(f: fn() @Stop @E -> ()) @E -> State<@E> {
    let state:State<@E> = {
        with @ctl Stop::pause = \k -> State::Waiting(k)
        f()
        State::End
    }
    state
}
pub fn runner<@E>() -> fn(fn() @Stop @E -> ()) @E -> State<@E> { begin<@E> }
pub fn finish<@E>(s:State<@E>) @E -> () {
    if let State::Waiting(k) = s { Ctl::unwind(k) }
}
pub fn forward<@E>(s:State<@E>) @E -> State<@E> {
    match s {
        State::Waiting(k) -> Ctl::resume(k)
        State::End -> State::End
    }
}
pub fn later() @Stop @Signal -> () { Stop::pause(); Signal::mark() }
pub fn armed() @Stop @Signal -> () { defer { Signal::mark() }; Stop::pause() }
pub fn before() @Stop @Signal -> () { Signal::mark(); Stop::pause() }
pub fn held() -> State<@Signal> { begin<@Signal>(armed) }
pub eff Tail { fn mark() -> () }
pub fn both() @Stop @Signal @Tail -> () { defer { Signal::mark() }; Stop::pause(); Tail::mark() }
pub fn held_both() -> State<@Signal @Tail> { begin<@Signal @Tail>(both) }
pub fn pick(arm:bool) -> State<@Signal> { if arm { begin<@Signal>(armed) } else { State::End } }
pub fn later_io() @Stop @io -> () { Stop::pause(); with Io::host(); Io::println("late") }
pub fn armed_io() @Stop @io -> () { defer { with Io::host(); Io::println("cleanup") }; Stop::pause() }
"#,
        &[
            (
                r#"fn later() @Lib::Stop @Lib::Signal -> () { Lib::Stop::pause(); Lib::Signal::mark() }
fn test() @no(Lib::Signal) -> Lib::State<@Lib::Signal> { Lib::begin<@Lib::Signal>(later) }"#,
                None,
            ),
            (
                r#"fn later() @Lib::Stop @Lib::Signal -> () { Lib::Stop::pause(); Lib::Signal::mark() }
fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::begin<@Lib::Signal>(later)) }"#,
                None,
            ),
            (
                r#"fn later() @Lib::Stop @Lib::Signal -> () { Lib::Stop::pause(); Lib::Signal::mark() }
fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::forward(Lib::begin<@Lib::Signal>(later))) }"#,
                Some("E0628"),
            ),
            (
                r#"fn armed() @Lib::Stop @Lib::Signal -> () { defer { Lib::Signal::mark() }; Lib::Stop::pause() }
fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::begin<@Lib::Signal>(armed)) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::forward<@Lib::Signal>(Lib::State::End)) }"#,
                None,
            ),
            (
                r#"fn test(state:Lib::State<@Lib::Signal>) @no(Lib::Signal) -> () { Lib::finish(state) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::held()) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::begin<@Lib::Signal>(Lib::later)) }"#,
                None,
            ),
            (
                r#"fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::begin<@Lib::Signal>(Lib::before)) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::begin<@Lib::Signal>(Lib::armed)) }"#,
                Some("E0628"),
            ),
            (
                "fn test() @Lib::Signal @no(Lib::Tail) -> () { Lib::finish(Lib::held_both()) }",
                None,
            ),
            (
                "fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::held_both()) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::pick(false)) }",
                None,
            ),
            (
                "fn test() @no(Lib::Signal) -> () { Lib::finish(Lib::pick(true)) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(io,block) -> () { Lib::finish(Lib::begin<@io>(Lib::later_io)) }",
                None,
            ),
            (
                "fn test() @no(io,block) -> () { Lib::finish(Lib::begin<@io>(Lib::armed_io)) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(io,block) -> () { Lib::finish(Lib::forward(Lib::begin<@io>(Lib::later_io))) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(Lib::Signal) -> () { let f=Lib::runner<@Lib::Signal>(); Lib::finish(f(Lib::later)) }",
                None,
            ),
            (
                "fn test() @no(Lib::Signal) -> () { let f=Lib::runner<@Lib::Signal>(); Lib::finish(f(Lib::armed)) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(io,block) -> () { Lib::finish(Lib::runner<@io>()(Lib::later_io)) }",
                None,
            ),
            (
                "fn test() @no(io,block) -> () { Lib::finish(Lib::runner<@io>()(Lib::armed_io)) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(io,block) -> () { Lib::finish(Lib::forward(Lib::runner<@io>()(Lib::later_io))) }",
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn imported_effect_order_is_independent_of_dependency_mount() -> Result<(), String> {
    check_imported_cases(
        r#"
use std/io
pub eff Signal { fn mark() -> () }
pub fn choose(n: U62) @io @Signal -> () {
    if n == 0 { Signal::mark(); return }
    with Io::host()
    Io::println("test")
}
pub fn run(f:fn(U62) @Signal @io -> (), n:U62) @Signal @io -> () { f(n) }
"#,
        &[
            (
                "fn test() @no(Lib::Signal) -> () { Lib::choose(0) }",
                Some("E0628"),
            ),
            (
                "fn test() @io @no(Lib::Signal) -> () { Lib::choose(1) }",
                None,
            ),
            (
                "fn test() @Lib::Signal @no(io) -> () { Lib::choose(0) }",
                None,
            ),
            ("fn test() @no(io) -> () { Lib::choose(1) }", Some("E0628")),
            (
                "fn test() @io @no(Lib::Signal) -> () { Lib::run(Lib::choose, 1) }",
                None,
            ),
            (
                "fn test() @Lib::Signal @no(io) -> () { Lib::run(Lib::choose, 0) }",
                None,
            ),
        ],
    )
}

#[test]
fn imported_parametric_effect_callbacks_use_applied_labels() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Mark<T> { fn put(x:T) -> () }
pub fn emit<T>(on:bool,x:T) @Mark<T> -> () { if on { Mark<T>::put(x) } }
pub fn run<@E>(on:bool,f:fn(bool,int) @E -> ()) @E -> () { f(on,1) }
"#,
        &[
            (
                "fn test() @no(Lib::Mark<int>) -> () { Lib::run(false,Lib::emit<int>) }",
                None,
            ),
            (
                "fn test() @no(Lib::Mark<int>) -> () { Lib::run(true,Lib::emit<int>) }",
                Some("E0628"),
            ),
            (
                r#"fn test() @no(panic) -> () { with Lib::Mark<int>::put = \_ -> panic("active"); Lib::run(true,Lib::emit<int>) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(panic) -> () { with Lib::Mark<int>::put = \_ -> panic("inactive"); Lib::run(false,Lib::emit<int>) }"#,
                None,
            ),
        ],
    )
}

#[test]
fn private_returned_actions_preserve_generic_effect_guards() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Emit<T> { fn write(value:T) -> () }
fn private_emit<Item>(enabled:bool,value:Item) @Emit<Item> -> () {
    if enabled { Emit<Item>::write(value) }
}
pub fn producer<T>() -> fn(bool,T) @Emit<T> -> () { private_emit<T> }
pub fn apply<@E>(enabled:bool,f:fn(bool,int) @E -> ()) @E -> () { f(enabled,1) }
"#,
        &[
            (
                "fn test() @no(Lib::Emit<int>) -> () { let f=Lib::producer<int>(); f(true,1) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(Lib::Emit<int>) -> () { let f=Lib::producer<int>(); f(false,1) }",
                None,
            ),
            (
                "fn test() @no(Lib::Emit<int>) -> () { Lib::apply(true,Lib::producer<int>()) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(Lib::Emit<int>) -> () { Lib::apply(false,Lib::producer<int>()) }",
                None,
            ),
        ],
    )
}

#[test]
fn invocation_of_returned_functions_has_its_own_input_slots() -> Result<(), String> {
    check_imported_cases(
        r#"
fn use_cb(on:bool,g:fn() -> int) -> int { if on { g() } else { 0 } }
pub fn function() -> fn(bool,fn() -> int) -> int { use_cb }
pub fn closure() -> fn(bool,fn() -> int) -> int { \b,g -> if b { g() } else { 0 } }
pub fn capture(f:fn() -> int) -> fn(fn() -> int) -> int { \_ -> f() }
pub fn make(seed:int) -> fn(int,fn(int) -> int) -> int { \n,g -> if seed>0 { g(n) } else { 42 } }
"#,
        &[
            (
                r#"fn test() @no(panic) -> int { let f=Lib::function(); f(true,\-> 1) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { let f=Lib::closure(); f(true,\-> 1) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { let f=Lib::function(); f(false,\-> panic("off")) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { let f=Lib::closure(); f(true,\-> panic("on")) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(panic) -> int { let f=Lib::capture(\-> 7); f(\-> panic("not the captured input")) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> int { let f=Lib::capture(\-> panic("captured")); f(\-> 7) }"#,
                Some("E0628"),
            ),
            (
                r#"fn fail(n:int) -> int { if n>0 {panic("active")}; n }
fn test() @no(panic) -> int { Lib::make(1)(0,fail) }"#,
                None,
            ),
            (
                r#"fn fail(n:int) -> int { if n>0 {panic("active")}; n }
fn test() @no(panic) -> int { Lib::make(0)(1,fail) }"#,
                None,
            ),
            (
                r#"fn fail(n:int) -> int { if n>0 {panic("active")}; n }
fn test() @no(panic) -> int { Lib::make(1)(1,fail) }"#,
                Some("E0628"),
            ),
        ],
    )
}

#[test]
fn returned_effect_polymorphic_functions_keep_the_invocation_guard() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Log { fn show() -> () }
fn go<@R>(use_it:bool, f:fn() @R -> ()) @R -> () { if use_it { f() } }
pub fn executor<@E>() -> fn(bool,fn() @E -> ()) @E -> () { go<@E> }
pub fn send() @Log -> () { Log::show() }
"#,
        &[
            (
                "fn test() @no(Lib::Log) -> () { let f=Lib::executor<@Lib::Log>(); f(true,Lib::send) }",
                Some("E0628"),
            ),
            (
                "fn test() @no(Lib::Log) -> () { let f=Lib::executor<@Lib::Log>(); f(false,Lib::send) }",
                None,
            ),
            (
                "fn test() @Lib::Log -> () { let f=Lib::executor<@Lib::Log>(); f(true,Lib::send) }",
                None,
            ),
            (
                r#"fn test() @no(panic) -> () { with Lib::Log::show = \-> panic("unused"); let f=Lib::executor<@Lib::Log>(); f(false,Lib::send) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> () { with Lib::Log::show = \-> panic("active"); let f=Lib::executor<@Lib::Log>(); f(true,Lib::send) }"#,
                Some("E0628"),
            ),
            (
                r#"fn test() @no(Lib::Log,panic) -> () { let f=Lib::executor<@Lib::Log>(); f(true,\-> ()) }"#,
                None,
            ),
            (
                r#"fn test() @no(panic) -> () { with Lib::Log::show = \-> panic("unused"); let f=Lib::executor<@Lib::Log>(); f(true,\-> ()) }"#,
                None,
            ),
        ],
    )
}

#[test]
fn captured_row_inputs_are_bound_at_factory_application() -> Result<(), String> {
    check_imported_cases(
        r#"
pub eff Note { fn mark() -> () }
pub fn mark() @Note -> () { Note::mark() }
pub fn off() -> () {}
pub fn bind<@E>(f:fn() @E -> ()) -> fn(bool) @E -> () {
    \b -> if b { f() }
}
"#,
        &[
            (
                "fn test() @no(Lib::Note) -> () { let f=Lib::bind<@Lib::Note>(Lib::mark); f(false) }",
                None,
            ),
            (
                "fn test() @no(Lib::Note) -> () { let f=Lib::bind<@Lib::Note>(Lib::off); f(true) }",
                None,
            ),
            (
                "fn test() @no(Lib::Note) -> () { let f=Lib::bind<@Lib::Note>(Lib::mark); f(true) }",
                Some("E0628"),
            ),
            (
                "fn test(x:fn() @Lib::Note -> ()) @no(Lib::Note) -> () { let f=Lib::bind<@Lib::Note>(x); f(true) }",
                Some("E0628"),
            ),
            (
                "fn test(b:bool) @no(Lib::Note) -> () { let f=Lib::bind<@Lib::Note>(Lib::mark); if !b { f(b) } }",
                None,
            ),
            (
                r#"fn test() @no(panic) -> () { with Lib::Note::mark=\->panic("inactive"); let f=Lib::bind<@Lib::Note>(Lib::off); f(true) }"#,
                None,
            ),
        ],
    )
}

#[test]
fn fixed_mutable_views_preserve_length_without_postconditions_across_interfaces()
-> Result<(), String> {
    check_imported_cases(
        r#"
pub mut fn paint(mut dst: [n]U8) -> () {
    if len(ref dst) > 0 { dst[0] = 42 }
}
pub mut fn copy_first(mut dst: [n]U8, ref src: [n]U8) -> () {
    if len(ref dst) > 0 { dst[0] = src[0] }
}
"#,
        &[
            (
                "mut fn forward(mut xs: []U8) -> () where -> Len<xs> == Len<Pre<xs>> { Lib::paint(mut xs) }",
                None,
            ),
            (
                "mut fn same(mut xs: [n]U8, ref src: [n]U8) -> () { Lib::copy_first(src: ref src, dst: mut xs) }",
                None,
            ),
            (
                "mut fn empty(mut xs: [0]U8) -> () { Lib::paint(mut xs) }",
                None,
            ),
            (
                "mut fn changed(mut xs: []U8) -> () where -> Len<xs> == Len<Pre<xs>> + 1 { Lib::paint(mut xs) }",
                Some("E0364"),
            ),
            (
                "mut fn short(mut xs: [2]U8, ref src: [1]U8) -> () { Lib::copy_first(mut xs, ref src) }",
                Some("E0364"),
            ),
            (
                "mut fn long(mut xs: [2]U8, ref src: [3]U8) -> () { Lib::copy_first(src: ref src, dst: mut xs) }",
                Some("E0364"),
            ),
            (
                "mut fn invalid(mut xs: [1]U8) -> () { Lib::paint(mut xs); xs[1] = 42 }",
                Some("E0362"),
            ),
        ],
    )
}

#[test]
fn static_blocks_capture_values_by_formal_across_interfaces() -> Result<(), String> {
    check_imported_cases(
        r#"
use std/core::All
pub fn below(xs: []int |> All<{\n: int -> n < limit}>, meta limit: int = 8) -> int {
    len(xs)
}
pub type fn InSpan<n: int, lo: int, hi: int> -> bool { lo <= n && n < hi }
pub fn before_last(xs: []int, i |> InSpan<0, { Len<xs> - 1 }>) -> int { xs[i + 1] }
"#,
        &[
            (
                "fn valid() -> int { Lib::below([7]) + Lib::below(limit: 10, xs: [9]) }",
                None,
            ),
            ("fn empty() -> int { Lib::below([], 0) }", None),
            ("fn range(xs: [](0..8)) -> int { Lib::below(xs) }", None),
            (
                "use std/core::All\nfn relay(meta cap: int, xs: []int |> All<{\\n: int -> n < cap}>) -> int { Lib::below(xs, cap) }",
                None,
            ),
            ("fn on_edge() -> int { Lib::below([8]) }", Some("E0364")),
            (
                "fn wrong() -> int { Lib::below(limit: 3, xs: [2, 3]) }",
                Some("E0364"),
            ),
            (
                "fn valid_index() -> int { Lib::before_last([10,20], 0) }",
                None,
            ),
            (
                "fn last() -> int { Lib::before_last([10,20], 1) }",
                Some("E0364"),
            ),
        ],
    )
}

#[test]
fn specialized_blocks_have_the_same_types_and_lengths_across_interfaces() -> Result<(), String> {
    check_imported_cases(
        r#"
pub type Box<T> = .{ value: T }
pub type Store<n: Nat> = [n]int
pub fn make(meta binary: bool = true) -> Box<{ if binary { <bytes> } else { <str> } }> {
    meta if binary { .{ value: bytes"yes" } } else { .{ value: "no" } }
}
pub fn count(meta n: Nat, xs: Store<{ n * 2 }>) -> int { len(xs) }
"#,
        &[
            (
                "fn valid() -> str { let a: bytes = Lib::make().value; Lib::make(false).value }",
                None,
            ),
            (
                "fn invalid() -> str { Lib::make(true).value }",
                Some("E0301"),
            ),
            (
                "fn valid() -> int { Lib::count(xs: [1,2,3,4], n: 2) }",
                None,
            ),
            (
                "fn invalid() -> int { Lib::count(2, [1,2,3]) }",
                Some("E0364"),
            ),
        ],
    )
}

#[test]
fn structured_task_calls_keep_per_slot_effects_and_lengths_across_imports() -> Result<(), String> {
    check_imported_cases(
        r#"
use std/task
pub fn run(jobs: (fn() &detach -> int, fn() &detach -> int)) @Task -> int {
    let (x, y) = Task::join(jobs)
    x + y
}
pub fn batch(jobs: []Task::TaskFn<int, @>) @Task -> new []int |> SameLen<jobs> {
    Task::join(jobs)
}
pub fn pair<@E, @F>(f: fn() @E &detach -> int, g: fn() @F &detach -> bool) @Task @E @F -> (int, bool) {
    Task::join((f, g))
}
"#,
        &[
            (
                r"use std/task
fn good() @Task @no(panic) -> int { Lib::run((\-> 1, \-> 2)) }",
                None,
            ),
            (
                r#"use std/task
fn bad() @Task @no(panic) -> int { Lib::run((\-> 1, \-> panic("danger"))) }"#,
                Some("E0628"),
            ),
            (
                r"use std/task
fn batch(jobs: [4]Task::TaskFn<int, @>) @Task -> int { Lib::batch(jobs)[3] }",
                None,
            ),
            (
                r"use std/task
fn batch(jobs: [4]Task::TaskFn<int, @>) @Task -> int { Lib::batch(jobs)[4] }",
                Some("E0362"),
            ),
            (
                r"use std/task
eff A { fn read() -> int }
eff B { fn check() -> bool }
fn good() @Task @A @B -> (int, bool) { Lib::pair(\-> A::read(), \-> B::check()) }",
                None,
            ),
            (
                r"use std/task
eff A { fn read() -> int }
eff B { fn check() -> bool }
fn bad() @Task @A -> (int, bool) { Lib::pair(\-> A::read(), \-> B::check()) }",
                Some("E0612"),
            ),
        ],
    )
}

#[test]
fn exported_value_arguments_keep_their_domains_when_imported() -> Result<(), String> {
    check_imported_cases(
        r#"
pub fn slot<n: U32>() -> U32 { n }
"#,
        &[
            ("fn good() -> int { Lib::slot<{ 40 + 2 }>() }", None),
            ("fn good() -> int { let f = Lib::slot<2>; f() }", None),
            ("fn bad() -> int { Lib::slot<-1>() }", Some("E0364")),
            ("fn bad() -> int { Lib::slot<true>() }", Some("E0323")),
            ("fn bad() -> int { let f = Lib::slot; f() }", Some("E0344")),
        ],
    )
}

#[test]
fn structured_parallel_calls_keep_projections_and_effect_rows_across_imports() -> Result<(), String>
{
    check_imported_cases(
        r#"
use std/parallel
pub fn run(jobs: .{ a: fn() @no(ctl, block) &detach -> int, z: fn() @no(ctl, block) &detach -> int }) -> int {
    let values = Parallel::join(jobs)
    values.a + values.z
}
pub fn batch(jobs: []fn() @no(ctl, block) &detach -> int) -> new []int |> SameLen<jobs> {
    Parallel::join(jobs)
}
pub fn pair<@E, @F>(f: fn() @E @no(ctl, block) &detach -> int, g: fn() @F @no(ctl, block) &detach -> bool) @E @F @no(ctl, block) -> (int, bool) {
    Parallel::join((f, g))
}
"#,
        &[
            (
                r"fn ok() @no(panic) -> int { Lib::run(.{ z: \-> 3, a: \-> 4 }) }",
                None,
            ),
            (
                r#"fn bad() @no(panic) -> int { Lib::run(.{ z: \-> panic("danger"), a: \-> 4 }) }"#,
                Some("E0628"),
            ),
            (
                r"fn ok(jobs: [3]fn() @no(ctl, block) &detach -> int) -> int { Lib::batch(jobs)[2] }",
                None,
            ),
            (
                r"fn bad(jobs: [3]fn() @no(ctl, block) &detach -> int) -> int { Lib::batch(jobs)[3] }",
                Some("E0362"),
            ),
            (
                r"eff A { fn read() -> int }
eff B { fn check() -> bool }
fn ok() @A @B -> (int, bool) { Lib::pair(\-> A::read(), \-> B::check()) }",
                None,
            ),
            (
                r"eff A { fn read() -> int }
eff B { fn check() -> bool }
fn bad() @A -> (int, bool) { Lib::pair(\-> A::read(), \-> B::check()) }",
                Some("E0612"),
            ),
        ],
    )
}

#[test]
fn length_contracts_follow_formal_positions_and_implicit_sizes() -> Result<(), String> {
    check_imported_cases(
        r#"
pub fn read(values: [size]int, index: Nat) -> int where index < size { values[index] }
pub fn required(values: []int, index: Nat) -> () where index < Len<values> { () }
"#,
        &[
            (
                "fn last() -> int { Lib::read(index: 1, values: [10, 20]) }",
                None,
            ),
            ("fn empty() -> () { Lib::required([], 0) }", Some("E0364")),
            ("fn first() -> () { Lib::required([10], 0) }", None),
            (
                "fn past_end() -> () { Lib::required(index: 2, values: [10, 20]) }",
                Some("E0364"),
            ),
            (
                "fn indirect() -> int { let read = Lib::read; read([10, 20], 2) }",
                Some("E0364"),
            ),
            (
                "fn indirect() -> int { let read = Lib::read; read([10, 20], 1) }",
                None,
            ),
        ],
    )
}

#[test]
fn mapped_tuple_bounds_survive_interface_specialization() -> Result<(), String> {
    check_imported_cases(
        r#"
pub fn pair(value: U8, meta masks: []U8) -> (per masks as mask -> 0..=mask) {
    (per masks as mask -> macro(bits { integer and {value} {mask} }))
}
"#,
        &[
            (
                "fn narrow(value: U8) -> 0..=0 { let (_, second) = Lib::pair(value, [7, 7]); second }",
                Some("E0364"),
            ),
            (
                "fn narrow(value: U8) -> 0..=0 { Lib::pair(value, [7, 7]).1 }",
                Some("E0364"),
            ),
            (
                "fn legal(value: U8) -> 0..=7 { let (_, second) = Lib::pair(value, [7, 7]); second }",
                None,
            ),
            (
                "fn legal(value: U8) -> 0..=7 { Lib::pair(value, [7, 7]).1 }",
                None,
            ),
        ],
    )
}

#[test]
fn inclusive_length_range_contract_preserves_all_endpoint_checks() -> Result<(), String> {
    for condition in [
        "start <= end && end <= Len<data>",
        "in(end, start..=Len<data>)",
    ] {
        let library = format!(
            "pub fn segment(data: []int, start: Nat, end: Nat) -> int where {condition} {{ end - start }}"
        );
        check_imported_cases(
            &library,
            &[
                ("fn full() -> int { Lib::segment([10, 20], 0, 2) }", None),
                ("fn empty() -> int { Lib::segment([10, 20], 2, 2) }", None),
                (
                    "fn reversed() -> int { Lib::segment([10, 20], 2, 1) }",
                    Some("E0364"),
                ),
                (
                    "fn past_end() -> int { Lib::segment([10, 20], 1, 3) }",
                    Some("E0364"),
                ),
            ],
        )?;
    }
    Ok(())
}

#[test]
fn public_macro_preserves_its_template_without_becoming_a_runtime_symbol() -> Result<(), String> {
    fn build(body: &str, parameter: &str) -> Result<Interface, String> {
        let source = format!(
            "pub sub Labels {{\n    pub macro fn label({parameter}: int) -> str {{ {body} }}\n}}\npub fn ordinary() -> int {{ 42 }}\n"
        );
        Driver
            .interface(&lib_package(&source))
            .map_err(|errors| format!("{errors:?}"))
    }
    let template = "macro { \"label\" }";
    let current = build(template, "value")?;
    let edited = build("macro {  \"label\" }", "value")?;
    let commented = build("macro { -- note\n        \"label\" }", "value")?;
    for revision in [&edited, &commented] {
        assert_eq!(current.abi_hash, revision.abi_hash);
        assert_eq!(current.codegen_abi_hash, revision.codegen_abi_hash);
        assert_eq!(current.behavior, revision.behavior);
        assert_ne!(current.eval_hash, revision.eval_hash);
        assert!(current.compare(revision).is_empty());
    }
    let quoted = build(template, "quote value")?;
    assert_ne!(current.abi_hash, quoted.abi_hash);
    assert!(
        current
            .compare(&quoted)
            .iter()
            .any(|error| error.code == Some(lang_source::diag::Code::E0552))
    );
    let key = "macro pkg/lib.ril::Labels::label";
    assert!(current.eval_items.contains_key(key));
    assert!(current.declarations.contains_key(key));
    assert_eq!(current.functions.len(), 1);
    assert!(current.functions.contains_key("pkg/lib.ril::ordinary"));
    let bytes = commented.encode().map_err(|error| error.to_string())?;
    let decoded = Interface::decode(&bytes)?;
    let source = decoded.modules.get("pkg/lib.ril").ok_or("missing module")?;
    assert!(source.contains("macro { -- note\n        \"label\" }"));
    assert!(!source.contains("42"));
    let mut consumer = bin_package("use dep/lib\nfn main() -> () { let _ = Lib::ordinary() }");
    consumer.insert("dep/lib.rili".into(), bytes);
    let diagnostics = Driver.check(&consumer, Stage::Access).result.diagnostics;
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    Ok(())
}

#[test]
fn private_static_macro_helpers_affect_evaluation_only() -> Result<(), String> {
    fn build(offset: i32, runtime: i32) -> Result<Interface, String> {
        let library = lib_package(&format!(
            "meta fn offset() -> int {{ {offset} }}\n\
             pub macro fn add(value: int) -> int {{ let amount = offset(); macro {{ value + amount }} }}\n\
             fn unrelated() -> int {{ {runtime} }}\n"
        ));
        Driver
            .interface(&library)
            .map_err(|errors| format!("{errors:?}"))
    }
    let original = build(1, 10)?;
    let edited = build(2, 10)?;
    assert_eq!(original.abi_hash, edited.abi_hash);
    assert_ne!(original.eval_hash, edited.eval_hash);
    assert_eq!(original.eval_hash, build(1, 20)?.eval_hash);
    assert!(edited.functions.is_empty());
    Ok(())
}

#[test]
fn expanding_one_function_preserves_the_authored_macro_in_its_interface() -> Result<(), String> {
    const DEFINITION: &str = "pub macro fn identity(value: int) -> int {\n    macro { -- retain this comment\n        value\n    }\n}";
    let library = lib_package(&format!(
        "{DEFINITION}\npub fn answer() -> int {{ macro(identity(42)) }}\n"
    ));
    let interface = Driver
        .interface(&library)
        .map_err(|errors| format!("{errors:?}"))?;
    let module = interface
        .modules
        .get("pkg/lib.ril")
        .ok_or("missing module")?;
    assert!(module.contains(DEFINITION), "{module}");
    assert!(!module.contains("42"), "{module}");
    assert!(interface.functions.contains_key("pkg/lib.ril::answer"));
    assert!(!interface.functions.contains_key("pkg/lib.ril::identity"));
    Ok(())
}

#[test]
fn interface_keeps_static_calls_and_materializes_member_lists() -> Result<(), String> {
    let provider = lib_package(
        r"
use std/template

macro fn members() -> Macro::Variants { macro { Running } }
pub type sum State { Idle; macro(members()) }
pub type fn Tags<Source |> Meta::Sum> -> type sum {
    <sum {
        macro(Template::each(Meta::sum_tags(<Source>), \tag -> macro {
            macro[Macro::identifier(tag)]
        }))
    }>
}
pub meta fn high(value: int) -> int {
    macro(bits { integer shift_right {value} 4 })
}
pub fn hidden_body() -> int { macro(bits { integer and 431 31 }) }
",
    );
    let interface = Driver
        .interface(&provider)
        .map_err(|errors| format!("{errors:?}"))?;
    let module = interface
        .modules
        .get("pkg/lib.ril")
        .ok_or("missing module")?;
    assert!(module.contains("macro(Template::each"), "{module}");
    assert!(
        module.contains("macro(bits { integer shift_right {value} 4 })"),
        "{module}"
    );
    assert!(!module.contains("macro(members())"), "{module}");
    assert!(!module.contains("431"), "{module}");
    let mut consumer = lib_package(
        r"
use library/lib as States
pub type StateTags = States::Tags<States::State>
meta(Meta::assert(States::high(171) == 10))
pub fn state() -> StateTags { StateTags::Running }
",
    );
    consumer.insert(
        "library/lib.rili".into(),
        interface.encode().map_err(|error| error.to_string())?,
    );
    let diagnostics = Driver
        .check(&consumer, lang_test::Stage::Access)
        .result
        .diagnostics;
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    Ok(())
}

#[test]
fn sum_widening_checks_spreads_and_visibility_across_interfaces() -> Result<(), String> {
    let library = lib_package(
        r"
pub type sum Network { Closed }
pub type sum Transport { ..Network; Disconnected }
pub type sum Error { ..Transport; Other }
pub type(sub) sum Hidden { ..Network; Additional }
pub type sum Unrelated { Closed }
",
    );
    let interface = Driver.interface(&library).map_err(|e| format!("{e:?}"))?;
    let wire = interface.encode().map_err(|e| e.to_string())?;
    let check = |target: &str| {
        let mut consumer = bin_package(&format!(
            "use dep/lib\nfn receive(error: Lib::Network) -> !<int, Lib::{target}> {{ Err(error) }}\nfn main() -> () {{}}\n"
        ));
        consumer.insert("dep/lib.rili".into(), wire.clone());
        Driver.check(&consumer, Stage::Access).result.diagnostics
    };
    let valid = check("Error");
    assert!(valid.is_empty(), "{valid:?}");
    for target in ["Hidden", "Unrelated"] {
        let errors = check(target);
        assert!(
            errors
                .iter()
                .any(|e| e.code == Some(lang_source::diag::Code::E0301)),
            "{target} produced {errors:?}"
        );
    }
    Ok(())
}
