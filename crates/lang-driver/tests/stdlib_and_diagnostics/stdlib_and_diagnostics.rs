use lang_driver::Driver;
use lang_source::diag::Code;
use lang_source::target::CompileTarget;
use lang_test::{Stage, Unit, VirtualPackage};

use super::run_aot;

#[test]
fn native_system_attribute_survives_interface_import() -> Result<(), String> {
    let source = br#"
use std/platform

meta(Meta::assert(Platform::NATIVE_SYS == Platform::Targets::(Platform::NATIVE_SYS_TARGETS)))

meta[Platform::NATIVE_SYS]
pub fn read_value() -> U32 { 42 }

meta[Platform::NATIVE_SYS]
pub sub Host {
    pub fn read_value() -> U32 { 7 }
}
"#;
    for target in [
        CompileTarget::Native,
        CompileTarget::C,
        CompileTarget::JsNode,
        CompileTarget::JsBrowser,
        CompileTarget::Py,
    ] {
        let mut library = VirtualPackage::new(Unit::Lib);
        library.target = target;
        library.entry = "pkg/bridge.ril".into();
        library.insert(library.entry.clone(), source.to_vec());
        let interface = Driver
            .interface(&library)
            .map_err(|diagnostics| format!("interface on {target}: {diagnostics:?}"))?
            .encode()
            .map_err(|error| error.to_string())?;
        for function in ["Bridge::read_value", "Bridge::Host::read_value"] {
            let mut consumer = VirtualPackage::new(Unit::Lib);
            consumer.target = target;
            consumer.insert("dep/bridge.rili".into(), interface.clone());
            consumer.insert(
                consumer.entry.clone(),
                format!("use dep/bridge\npub fn read() -> U32 {{ {function}() }}\n").into_bytes(),
            );
            let diagnostics = Driver.check(&consumer, Stage::Access).result.diagnostics;
            if matches!(target, CompileTarget::Native | CompileTarget::C) {
                assert!(
                    diagnostics.is_empty(),
                    "{target} {function}: {diagnostics:?}"
                );
            } else {
                assert!(
                    diagnostics
                        .iter()
                        .any(|diagnostic| diagnostic.code == Some(Code::E0911)),
                    "{target} {function}: {diagnostics:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn native_system_attribute_respects_target_kind_uniqueness_and_visibility() {
    for (source, expected) in [
        ("meta[Platform::NATIVE_SYS]\ntype nom Invalid", Code::E0708),
        (
            "meta[Platform::NATIVE_SYS]\nmeta[Platform::Targets::([\"native\"])]\nfn duplicate() -> () {}",
            Code::E0708,
        ),
        (
            "meta let PRIVATE_GATE = Platform::NATIVE_SYS\nmeta[PRIVATE_GATE]\npub fn exposed() -> () {}",
            Code::E0910,
        ),
    ] {
        let mut package = VirtualPackage::new(Unit::Lib);
        package.insert(
            package.entry.clone(),
            format!("use std/platform\n{source}\n").into_bytes(),
        );
        let diagnostics = Driver.check(&package, Stage::Access).result.diagnostics;
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == Some(expected)),
            "{source}: {diagnostics:?}"
        );
    }
}

#[test]
fn self_hosted_stdlib_combinators_execute_under_gc_stress() -> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
        fn main() @io -> () {
            with Io::host()
            assert(Int::abs(-42) == 42)
            assert(Int::min(42, 6) == 6)
            assert(Int::max(42, 6) == 42)
            assert(Int::clamp(43, 0, 40) == 40)

            let xs = [10, 20, 30, 40]
            assert(xs?[2] == Some(30))
            assert(xs?[-1] == None)
            assert(xs?[4] == None)
            assert(Array::contains(xs, 20))
            assert(!Array::contains(xs, 99))

            let doubled = Array::map(xs, \x -> x * 2)
            assert(len(doubled) == 4 && doubled[0] == 20 && doubled[3] == 80)

            let big = Array::filter(xs, \x -> x >= 25)
            assert(len(big) == 2 && big[0] == 30 && big[1] == 40)

            assert(Array::fold(xs, 0, \acc, x -> acc + x) == 100)
            assert(Array::any(xs, \x -> x == 30) && !Array::any(xs, \x -> x > 100))
            assert(Array::all(xs, \x -> x > 0) && !Array::all(xs, \x -> x < 30))
            assert(Array::find(xs, \x -> x > 25) == Some(30))
            assert(Array::find(xs, \x -> x > 99) == None)

            let raw = String::encode_utf8("ril-std")
            assert(String::decode_utf8(raw) == Some("ril-std"))
            assert(String::decode_utf8(String::encode_utf8("ril-std")) == Some("ril-std"))
            Io::println("std-ok")
        }
    "#;
    run_aot(source, "std-ok\n")
}

#[test]
fn private_stdlib_intrinsics_are_hidden_and_array_get_is_removed() {
    let mut private_call = VirtualPackage::new(Unit::Bin);
    private_call.insert(
        private_call.entry.clone(),
        b"fn main() -> () { let _ = String::is_whitespace_scalar(32) }\n".to_vec(),
    );
    let checked = Driver.check(&private_call, Stage::Hir);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0201)),
        "expected E0201 private-item error for internal stdlib helper, got {:?}",
        checked.result.diagnostics
    );

    let mut removed_get = VirtualPackage::new(Unit::Bin);
    removed_get.insert(
        removed_get.entry.clone(),
        b"fn main() -> () { let _ = Array::get([1, 2], 0) }\n".to_vec(),
    );
    let checked = Driver.check(&removed_get, Stage::Hir);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0209)),
        "expected E0209 unresolved-member error for Array::get, got {:?}",
        checked.result.diagnostics
    );
}

#[test]
fn top_level_monomorphization_projects_out_unrelated_caller_type_params() -> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
        fn helper(x: int) -> int { x + 1 }
        fn identity<U>(x: U) -> U { x }
        fn wrap<T>(x: T, n: int) -> int {
            let _ = x
            helper(identity(n))
        }
        fn main() @io -> () {
            with Io::host()
            assert(wrap(1, 10) == 11)
            assert(wrap("hi", 20) == 21)
            assert(wrap(true, 30) == 31)
            Io::println("mono-ok")
        }
    "#;
    let mut package = VirtualPackage::new(Unit::Bin);
    package.insert(package.entry.clone(), source.as_bytes().to_vec());

    let clif = Driver
        .clif(&package)
        .map_err(|diags| format!("clif failed: {diags:?}"))?;
    let helper_count = clif.matches("; pkg/main.ril::helper\n").count();
    let identity_count = clif.matches("; pkg/main.ril::identity\n").count();
    assert_eq!(
        helper_count, 1,
        "non-generic top-level helper must be monomorphized once across wrap<int/str/bool>\n{clif}"
    );
    assert_eq!(
        identity_count, 1,
        "identity<int> must be monomorphized once across wrap<int/str/bool>\n{clif}"
    );

    run_aot(source, "mono-ok\n")
}

#[test]
fn access_diagnostics_attach_secondary_labels_and_help() -> Result<(), String> {
    let mut pkg_e0501 = VirtualPackage::new(Unit::Lib);
    pkg_e0501.insert(
        pkg_e0501.entry.clone(),
        br#"
        fn bad() -> () {
            let x = 1
            x = 2
        }
        "#
        .to_vec(),
    );
    let checked = Driver.check(&pkg_e0501, Stage::Access);
    let diag = checked
        .result
        .diagnostics
        .iter()
        .find(|d| d.code == Some(Code::E0501))
        .ok_or_else(|| format!("expected E0501, got {:?}", checked.result.diagnostics))?;
    assert!(
        !diag.labels().is_empty(),
        "expected secondary declaration label on E0501"
    );
    assert!(
        !diag.help().is_empty(),
        "expected actionable help hint on E0501"
    );

    let mut pkg_e0548 = VirtualPackage::new(Unit::Lib);
    pkg_e0548.insert(
        pkg_e0548.entry.clone(),
        br#"
        type Boxed = .{ var n: int }
        fn take(new b: Boxed) -> int { b.n += 1; b.n }
        fn bad() -> int {
            let mut b = Boxed.{ var n: 1 }
            b.n += 1
            take(b)
        }
        "#
        .to_vec(),
    );
    let checked = Driver.check(&pkg_e0548, Stage::Access);
    let diag = checked
        .result
        .diagnostics
        .iter()
        .find(|d| d.code == Some(Code::E0548))
        .ok_or_else(|| format!("expected E0548, got {:?}", checked.result.diagnostics))?;
    assert!(
        !diag.labels().is_empty(),
        "expected secondary var-slot declaration label on E0548"
    );
    Ok(())
}

#[test]
fn prelude_real_sums_platform_math_and_removed_aliases() -> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
        use std/bytes
        use std/math
                use std/platform

        fn check_set_sig(s: Set<int>) -> int { len(s) }

        fn main() @io -> Result<(), str> {
            with Io::host()
            let opt: Option<int> = Option::Some(42)
            assert(opt == Some(42))
            let none_val: Option<int> = Option::None
            assert(none_val == None)

            let res: Result<int, str> = Result::Ok(7)
            assert(res == Ok(7))
            let err_val: Result<int, str> = Result::Err("boom")
            assert(err_val == Err("boom"))

            let caught = Panic::recover(\-> { panic("oops"); 1 })
            match caught {
                Result::Ok(_) -> panic("expected panic")
                Result::Err((info)) -> assert(Panic::message(info) == "oops")
            }

            assert(len(Platform::OS) > 0)
            assert(len(Platform::ARCH) > 0)
            assert(Platform::HAS_OPENAT || !Platform::HAS_OPENAT)

            assert(Int::abs(-9) == 9)
            assert(Float::abs(-2.5) == 2.5)
            assert(Int::min(3, 7) == 3 && Float::min(3.0, 7.0) == 3.0)
            assert(Int::max(3, 7) == 7 && Float::max(3.0, 7.0) == 7.0)
            assert(Int::clamp(15, 0, 10) == 10 && Float::clamp(15.0, 0.0, 10.0) == 10.0)
            assert(Math::PI > 3.14 && Math::E > 2.71)
            assert(len(String::encode_utf8("ab")) == 2)
            let _ = check_set_sig
            Io::println("wave-a-ok")
            Result::Ok()
        }
    "#;
    run_aot(source, "wave-a-ok\n")?;

    for bad in [
        "fn main() -> () { let _ = Float::to_int(1.0) }\n",
        "fn main() -> () { let _ = String::from_bytes(bytes\"a\") }\n",
        "fn main() -> () { let _ = Bytes::from_str(\"a\") }\n",
    ] {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), bad.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Hir);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(Code::E0209)),
            "expected E0209 for unknown module member `{bad}`, got {:?}",
            checked.result.diagnostics
        );
    }
    Ok(())
}

#[test]
fn wave_b_stdlib_primitives_set_sort_first_class_and_named_args() -> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
        fn sub_named(left: int, right: int) -> int { left - right }

        fn main() @io -> () {
            with Io::host()
            -- Array::{pop, insert, remove, sort, clear, len}
            let mut xs = [30, 10, 20]
            Array::sort(mut xs)
            assert(xs == [10, 20, 30])
            Array::insert(mut xs, 1, 15)
            assert(xs == [10, 15, 20, 30])
            assert(Array::remove(mut xs, 2) == 20)
            assert(Array::pop(mut xs) == Some(30))
            assert(len(ref xs) == 2)
            Array::clear(mut xs)
            assert(len(ref xs) == 0 && Array::pop(mut xs) == None)

            -- Map::{insert, remove, clear, keys, values} & in(...)
            let mut m: [str: int] = [:]
            m["a"] = 1
            m["b"] = 2
            assert(len(ref m) == 2)
            assert(in("a", m) && !in("z", m))
            assert(m?["b"] == Some(2))
            assert(Map::keys(ref m) == ["a", "b"])
            assert(Map::values(ref m) == [1, 2])
            assert(Map::remove(mut m, "a") == Some(1))
            assert(Map::remove(mut m, "a") == None)
            Map::clear(mut m)
            assert(len(ref m) == 0)

            -- Set::{empty, from_array, insert, remove, clear, to_array}, in(...), clone, ==, recur
            let mut s: Set<int> = Set::create()
            Set::insert(mut s, 10)
            Set::insert(mut s, 20)
            Set::insert(mut s, 10)
            assert(len(ref s) == 2)
            assert(in(10, s) && !in(99, s))
            assert(Set::to_array(ref s) == [10, 20])
            let s2 = Set::from_array([20, 10, 20])
            assert(s == s2)
            let s3 = clone(ref s)
            assert(s3 == s2)
            let s2_items = Set::to_array(s2)
            let sum = loop 0..len(s2_items) as i..end, 0 as acc {
                recur((i + 1)..end, acc + s2_items[i])
            } else {
                acc
            }
            assert(sum == 30)
            assert(Set::remove(mut s, 10) && !Set::remove(mut s, 10))
            assert(len(ref s) == 1)
            Set::clear(mut s)
            assert(len(ref s) == 0)

            -- String::split + named args + first-class primitives + indirect named args
            let parts = String::split(separator: ",", text: "alpha,beta,gamma")
            assert(parts == ["alpha", "beta", "gamma"])
            let joined = String::join(separator: "-", parts: parts)
            assert(joined == "alpha-beta-gamma")

            let f_to_f64: fn(int) -> f64 = Int::to_float<f64>
            let floats = Array::map([1, 2, 3], f_to_f64)
            assert(floats == [1.0, 2.0, 3.0])

            -- BigInt to_float overflow returns +-infinity rather than panicking
            let huge = macro(bits { integer shift_left 1 2000 })
            let inf = Int::to_float<f64>(huge)
            assert(inf > 1.0e300 && Float::to_int_truncating(inf) == None)

            let f_sub: fn(left: int, right: int) -> int = sub_named
            assert(f_sub(right: 3, left: 10) == 7)

            Io::println("wave-b-ok")
        }
    "#;
    run_aot(source, "wave-b-ok\n")?;

    // Unified len() rejects non-HasLen values and module-specific len() is not exported.
    for (src, code) in [
        (
            "fn main() -> () { let _ = Map::contains([\"a\": 1], \"a\") }\n",
            Code::E0209,
        ),
        (
            "fn main() -> () { let _ = Map::len([\"a\": 1]) }\n",
            Code::E0209,
        ),
        (
            "fn main() -> () { let _ = Array::len([1, 2]) }\n",
            Code::E0209,
        ),
        (
            "fn main() -> () { let _ = len(ref \"abc\") }\n",
            Code::E0401,
        ),
        (
            "fn main() -> () { let _ = String::repr(ref 42) }\n",
            Code::E0401,
        ),
        (
            "fn main() -> () { let xs = [3, 1, 2]; Array::sort(mut xs) }\n",
            Code::E0520,
        ),
        (
            "mut fn f(mut xs: []int) &mut -> () { Array::sort(mut xs) }\n",
            Code::E0120,
        ),
        (
            "fn main() -> () { let mut xs = [true, false]; Array::sort(mut xs) }\n",
            Code::E0306,
        ),
    ] {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Access);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(code)),
            "expected {code:?} for `{src}`, got {:?}",
            checked.result.diagnostics
        );
    }
    Ok(())
}

#[test]
fn ref_pipeline_diagnostics_guide_e0401_e0405_and_e0406() {
    let cases = [
        (
            "fn main() -> () { let mut mm: [str: int] = [\"a\": 1]; let _ = String::repr(ref mm |> len) }\n",
            Code::E0401,
            "x |> ref f(...)",
            true,
        ),
        (
            "fn main() -> () { let mut mm: [str: int] = [\"a\": 1]; let _ = mm |> len }\n",
            Code::E0405,
            "place `ref` after `|>`",
            true,
        ),
        (
            "fn id_arr(xs: []int) -> []int { xs }\nfn main() -> () { let xs = [1, 2]; let _ = len(ref xs |> id_arr) }\n",
            Code::E0406,
            "x |> ref f(...)",
            true,
        ),
    ];
    for (src, expected_code, expected_help, expect_safe_fix) in cases {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Access);
        let diag = checked
            .result
            .diagnostics
            .iter()
            .find(|d| d.code == Some(expected_code))
            .unwrap_or_else(|| {
                panic!(
                    "expected {expected_code:?} for `{src}`, got {:?}",
                    checked.result.diagnostics
                )
            });
        assert!(
            diag.help().iter().any(|h| h.contains(expected_help)),
            "expected help containing `{expected_help}` for {expected_code:?}, got {:?}",
            diag.help()
        );
        assert!(
            !diag.labels().is_empty(),
            "expected pipeline secondary label on {expected_code:?}: {diag:?}"
        );
        if expect_safe_fix {
            assert!(
                diag.fixes()
                    .iter()
                    .any(|f| f.safety == lang_source::fix::FixSafety::Safe),
                "expected Safe CallSiteMode fix on {expected_code:?}: {diag:?}"
            );
        }
    }
}

#[test]
fn primitive_manifest_runtime_symbols_exist_in_ril_rt() {
    let rt_symbols: std::collections::HashSet<&str> = lang_cgen_native::runtime_symbol_names()
        .into_iter()
        .collect();
    for spec in lang_hir::PRIMITIVE_FNS {
        if let Some(symbol) = spec.runtime_symbol() {
            assert!(
                rt_symbols.contains(symbol),
                "PRIMITIVE_FNS entry {}::{} references missing lang-rt symbol `{symbol}`",
                spec.module,
                spec.name
            );
        }
    }
}
