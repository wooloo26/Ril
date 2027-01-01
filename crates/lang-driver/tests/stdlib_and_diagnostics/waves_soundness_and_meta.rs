use lang_driver::Driver;
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

use super::run_aot;

#[test]
fn mismatched_types_only_qualify_ambiguous_names() {
    let mut package = VirtualPackage::new(Unit::Lib);
    for path in ["pkg/http.ril", "pkg/net.ril"] {
        package.insert(
            path.into(),
            b"pub type sum Error { Failed }\npub sub Wire { pub type nom Error(int) }\n".to_vec(),
        );
    }
    package.insert(
        package.entry.clone(),
        br#"
use pkg/http
use pkg/net

fn direct(value: Net::Error) -> Http::Error { value }
fn nested(value: !<int, Net::Error>) -> !<int, Http::Error> { value }
fn deep(value: Net::Wire::Error) -> Http::Wire::Error { value }
fn ordinary(value: str) -> int { value }
"#
        .to_vec(),
    );
    let diagnostics = Driver.check(&package, Stage::Type).result.diagnostics;
    for message in [
        "expected Http::Error, found Net::Error",
        "expected !<int, Http::Error>, found !<int, Net::Error>",
        "expected Http::Wire::Error, found Net::Wire::Error",
        "expected int, found str",
    ] {
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == Some(Code::E0301)
                    && diagnostic.message == message),
            "missing {message}: {diagnostics:?}"
        );
    }
}

#[test]
fn wave_c_soundness_static_checks_narrowing_patterns_and_nominals() -> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
        type nom UserId(int)
        type nom Config(.{ host: str = "localhost", port: int = 8080 })
        meta let DEFAULT_CFG = Config::(.{ port: 9000 })

        fn writable_only<T |> Meta::Writable>(v: T) -> T { v }

        fn narrow_and(x: ?int) -> bool { x != None && x > 5 }
        fn narrow_or(x: ?int) -> bool { x == None || x > 5 }

        fn exit_from_let_else(xs: []?int) -> int {
            loop @diverge 0 as i {
                let Some(Some(v)) = xs?[i] else { return i }
                let _ = v
                recur(i + 1)
            }
        }

        fn main() @io -> () {
            with Io::host()
            -- Nominal wrap inside closure
            let ids = Array::map([1, 2, 3], \x -> UserId::(x))
            assert(len(ids) == 3 && ids[0]._ == 1 && ids[2]._ == 3)

            -- Prelude static checks & helpers
            assert(UserId::(4)._ == 4)
            assert(writable_only([1, 2]) == [1, 2])
            assert(len("abc") == 3)

            -- Static record defaults evaluated
            assert(DEFAULT_CFG._.host == "localhost" && DEFAULT_CFG._.port == 9000)

            -- Safe map indexing preserves ??int
            let m: [str: ?int] = ["a": None, "b": Some(7)]
            let got_a: ??int = m?["a"]
            let got_b: ??int = m?["b"]
            let got_c: ??int = m?["c"]
            assert(got_a == Some(None) && got_b == Some(Some(7)) && got_c == None)

            -- Narrowing across && and || + return inside let..else
            assert(narrow_and(Some(10)) && !narrow_and(None))
            assert(narrow_or(None) && narrow_or(Some(10)) && !narrow_or(Some(1)))
            assert(exit_from_let_else([Some(1), Some(2), None]) == 2)

            Io::println("wave-c-ok")
        }
    "#;
    run_aot(source, "wave-c-ok\n")?;

    for (src, code) in [
        ("fn main() -> () { let _ = \"abc\"[0] }\n", Code::E0352),
        ("fn main() -> () { let _ = bytes\"abc\"[5] }\n", Code::E0362),
        (
            "fn main() -> () { let r = .{ a: 1 }; let i = 0; let _ = r[i] }\n",
            Code::E0337,
        ),
        (
            "fn f(x: int<str>) -> int { x }\nfn main() -> () {}\n",
            Code::E0340,
        ),
        (
            "fn f(x: Option<int, str>) -> () { let _ = x }\nfn main() -> () {}\n",
            Code::E0340,
        ),
        (
            "fn f<T |> Meta::Writable>(x: T) -> T { x }\nfn main() -> () { let _ = f(1) }\n",
            Code::E0301,
        ),
        ("fn main() -> () { let _ = 1._ }\n", Code::E0301),
        ("fn main() -> () { let _ = len(1) }\n", Code::E0301),
        (
            "use std/core::HasLen\nfn f<T |> HasLen>(x: T) -> T { x }\nfn main() -> () { let _ = f(1) }\n",
            Code::E0301,
        ),
        (
            "type sum BadKey { Num(f64) }\nfn f(m: [BadKey: int]) -> () { let _ = m }\nfn main() -> () {}\n",
            Code::E0328,
        ),
        (
            "type sum FnSum { Call(fn() -> int) }\nfn f(a: FnSum, b: FnSum) -> bool { a == b }\nfn main() -> () {}\n",
            Code::E0327,
        ),
        (
            "fn main() -> () { match \"hi\" { str[] -> ()\n _ -> () } }\n",
            Code::E0349,
        ),
        (
            "fn main() -> () { loop Some(1) as Some(v) { let _ = v } }\n",
            Code::E0345,
        ),
        ("fn main() -> () { loop { 42 } }\n", Code::E0301),
        (
            "type sum A { Tag }\ntype sum B { Tag }\nfn f(a: A) -> () { match a { B::Tag -> ()\n _ -> () } }\nfn main() -> () {}\n",
            Code::E0301,
        ),
        (
            "type nom U(.{ id: int })\ntype nom V(.{ id: int })\nfn f(u: U) -> int { let V::(.{ id }) = u; id }\nfn main() -> () {}\n",
            Code::E0301,
        ),
        (
            "fn main() -> () { let _: .{ var x: int } = .{ x: 1 } }\n",
            Code::E0357,
        ),
    ] {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
        let checked = Driver.check(&pkg, Stage::Type);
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
fn wave_d_effects_guards_recover_panic_and_ctl() -> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
        type Box = .{ var v: int }
        eff Tag { fn mark() -> int }
        eff Yield { fn emit(value: int) @ctl -> () }

        fn make_box() -> new Box { .{ var v: 7 } }
        fn take_plain(f: fn() -> Box) -> int { f().v }
        ref fn make_ref_reader(ref b: Box) &env -> new(ref b) fn() &up(ref) -> int { \-> b.v }
        mut fn take_up(mut f: fn() &up -> int) -> int { f() }
        ref fn ref_alias(ref a: Box, ref b: Box = a) -> int { b.v }
        fn take_eff(f: fn() @Tag -> int) -> bool {
            let _ = f
            true
        }

        fn main() @io -> () {
            with Io::host()
            -- -> new T into -> T
            assert(take_plain(make_box) == 7)

            -- &up(ref) into &up
            let mut b: Box = .{ var v: 9 }
            b.v = 11
            let mut up_fn: fn() &up -> int = make_ref_reader(ref b)
            assert(take_up(mut up_fn) == 11)
            assert(ref_alias(ref b) == 11)

            -- ctl Yield + Ctl::unwind(k) + defer cleanup
            let mut out: []int = []
            var unwound = false
            {
                with @ctl Yield::emit = \v, k -> {
                    Array::push(mut out, v)
                    if len(ref out) < 2 { Ctl::resume(k) } else { Ctl::unwind(k) }
                }
                defer { unwound = true }
                let _ = Array::map([10, 20, 30], \x -> { Yield::emit(x); x })
            }
            assert(unwound && out == [10, 20])
            assert(take_eff(\-> Tag::mark()))

            Io::println("wave-d-ok")
        }
    "#;
    run_aot(source, "wave-d-ok\n")?;

    for (src, stage, code) in [
        (
            "fn take_noup(f: fn() &no(up) -> ()) -> () { f() }\nfn bad(f: fn() &up(ref) -> ()) -> () { take_noup(f) }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0534,
        ),
        (
            "type Box = .{ var v: int }\nref fn f(ref a: Box, n: int = a.v) -> int { n }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0409,
        ),
        (
            "fn in_range(v: int, lo: int, hi: int) -> ?() { if v >= lo && v <= hi { Some(()) } else { None } }\nfn f(x: int |> in_range) -> ?int { Some(x) }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0365,
        ),
        (
            "fn main() -> () { let _ = Panic::recover(42) }\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "fn main() -> () { let _ = Panic::recover(\\x: int -> x) }\n",
            Stage::Type,
            Code::E0314,
        ),
        (
            "eff Y { fn step() @ctl -> () }\nfn main() -> () { with @ctl Y::step = \\k -> { let _ = Panic::recover(\\-> Ctl::unwind(k)); () }; Y::step() }\n",
            Stage::Type,
            Code::E0625,
        ),
        (
            "eff Y { fn step() @ctl -> () }\nfn main() -> () { with @ctl Y::step = \\k -> Ctl::resume(k); let _ = Panic::recover(\\-> Y::step()); () }\n",
            Stage::Type,
            Code::E0616,
        ),
        (
            "eff Y { fn step() @ctl -> () }\nfn main() -> () { with Y::step = \\k -> Ctl::resume(k); Y::step() }\n",
            Stage::Type,
            Code::E0623,
        ),
        (
            "eff Y { fn step() @ctl -> () }\nfn bad() @Y -> () { defer Y::step() }\nfn main() -> () { with @ctl Y::step = \\k -> Ctl::resume(k); bad() }\n",
            Stage::Access,
            Code::E0616,
        ),
        (
            "eff Y { fn step() @ctl -> () }\nfn main() -> () { with @ctl Y::step = \\k -> { let _ = k; () }; Y::step() }\n",
            Stage::Access,
            Code::E0625,
        ),
    ] {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
        let checked = Driver.check(&pkg, stage);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(code)),
            "expected {code:?} at {stage:?} for `{src}`, got {:?}",
            checked.result.diagnostics
        );
    }
    Ok(())
}

#[test]
fn wave_e_introspection_type_patterns_and_parser_conformance() -> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
                type nom Pair(int, str)
        type nom Config(.{ host: str = "localhost", port: int })
        type nom Box<T>(.{ item: T })
        type sum Shape { Circle(f64); Rect(f64, f64); Unit }

        type fn UnwrapBox<T> -> type {
            match <T> {
                <Box<let X>> -> <X>
                <Set<let X>> -> <X>
                <[let K: let M let V]> -> <(K, V)>
                _ -> <int>
            }
        }
        type fn DropHost<T> -> type {
            match <T> {
                <.{ host: str, ..let Rest }> -> <Rest>
                _ -> <.{}>
            }
        }
        type CirclePayload = Shape.["Circle"]
        type Dict<K, A: Meta::Access, V> = [K: A V]
        type FieldRec<S: Meta::Slot, A: Meta::Access, V> = .{ S A item: V }

        fn main() @io -> () {
            with Io::host()
            -- Self-hosted HasLen in std/prelude.ril
            assert(len("hello") == 5)
            assert(len([1, 2, 3]) == 3)
            assert(len(["a": 1]) == 1)
            assert(len(Set::from_array([1, 2])) == 2)

            -- Structural type pattern matching (Box<let X>, Set<let X>, [K: M V], ..let Rest)
            let b: UnwrapBox<Box<str>> = "unboxed"
            let s: UnwrapBox<Set<int>> = 99
            let kv: UnwrapBox<[str: int]> = ("k", 7)
            let rest: DropHost<.{ host: str, port: int }> = .{ port: 80 }
            let r: CirclePayload = 3.5
            let d: Dict<str, Meta::Access::Immutable, int> = ["x": 1]
            let fr: FieldRec<Meta::Slot::Let, Meta::Access::Immutable, int> = .{ item: 5 }
            assert(b == "unboxed" && s == 99 && kv.0 == "k" && kv.1 == 7 && rest.port == 80)
            assert(r == 3.5 && d?["x"] == Some(1) && fr.item == 5)

            -- Runtime static folding of Meta::{type_name, field_keys, fields, tuple_len, sum_tags, type_kind, has_default, default_value}
            assert(meta(Meta::type_name(<int>)) == "int")
            assert(meta(Meta::tuple_arity(<()>)) == 0)
            assert(meta(Meta::tuple_arity(<Pair>)) == 2)
            assert(meta(Meta::field_keys(<Config>)) == ["host", "port"])
            assert(len(meta(Meta::fields(<Config>))) == 2)
            assert(len(meta(Meta::sum_tags(<Shape>))) == 3)
            assert(meta(Meta::type_kind(<int>)) == Meta::TypeKind::Primitive)
            assert(meta(Meta::type_kind(<()>)) == Meta::TypeKind::Unit)
            assert(meta(Meta::type_kind(<(int, str)>)) == Meta::TypeKind::Tuple)
            assert(meta(Meta::type_kind(<Shape>)) == Meta::TypeKind::Sum)
            assert(meta(Meta::type_kind(<Set<int>>)) == Meta::TypeKind::Set)
            assert(meta(Meta::is_writable(<Set<int>>)))
            assert(meta(Meta::type_kind(<Panic::Report>)) == Meta::TypeKind::Nominal)
            assert(!meta(Meta::is_writable(<Panic::Report>)))
            assert(meta(Meta::type_kind(<type<int>>)) == Meta::TypeKind::Meta)
            assert(meta(Meta::has_default(<Config>, "host")))
            assert(!meta(Meta::has_default(<Config>, "port")))
            assert(meta(Meta::default_value(<Config>, "host")) == Some("localhost"))
            assert(meta(Meta::default_value(<Config>, "port")) == None)

            -- mut element update in recur
            let mut boxes: [mut].{ var n: int } = [.{ var n: 1 }, .{ var n: 2 }]
            loop 0..len(ref boxes) as i..end {
                boxes[i].n += 10
                recur((i + 1)..end)
            }
            assert(boxes[0].n == 11 && boxes[1].n == 12)

            Io::println("wave-e-ok")
        }
    "#;
    run_aot(source, "wave-e-ok\n")?;

    for (src, stage, code) in [
        (
            "fn f(x: [var][]int) -> () { let _ = x }\nfn main() -> () {}\n",
            Stage::Parse,
            Code::E0356,
        ),
        (
            "fn f(x: (int @io, str)) -> () { let _ = x }\nfn main() -> () {}\n",
            Stage::Parse,
            Code::E0613,
        ),
        (
            "type Bad = int @io\nfn main() -> () {}\n",
            Stage::Parse,
            Code::E0613,
        ),
        (
            "fn main() -> () { var MAX = 1; let _ = MAX }\n",
            Stage::Parse,
            Code::E0101,
        ),
        (
            "meta let MAX = 1\nfn main() -> () { let MAX = 1 }\n",
            Stage::Hir,
            Code::E0103,
        ),
        (
            "fn main() -> () { pub let x = 1; let _ = x }\n",
            Stage::Parse,
            Code::E0120,
        ),
        (
            "fn main() -> () { var via x = 1; let _ = x }\n",
            Stage::Parse,
            Code::E0403,
        ),
        (
            "fn main() -> () { use ref x = 1; let _ = x }\n",
            Stage::Parse,
            Code::E0208,
        ),
        (
            "fn main() -> () { var x = Some(1) else { return }; let _ = x }\n",
            Stage::Parse,
            Code::E0120,
        ),
        (
            "type fn F<U> = <U>\nfn main() -> () {}\n",
            Stage::Parse,
            Code::E0124,
        ),
        (
            "type fn G<x> -> type { <int> }\nfn main() -> () {}\n",
            Stage::Parse,
            Code::E0544,
        ),
        (
            "fn f(x: .{ mut n: int }) -> () { let _ = x }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0401,
        ),
        (
            "fn f(x: (var []int, int)) -> () { let _ = x }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0356,
        ),
        (
            "fn main() -> () { let _: .{ a: int, .. } = .{ a: 1 } }\n",
            Stage::Type,
            Code::E0344,
        ),
        (
            "fn f() -> .{ a: int, .. } { .{ a: 1 } }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0344,
        ),
        (
            "meta let BAD = Meta::sum_tags(<int>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "type nom Cfg(.{ host: str = \"a\" })\nmeta let BAD = Meta::has_default(<Cfg>, \"missing\")\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0364,
        ),
        (
            "meta let BAD = Meta::attributes(<int>, <str>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "meta let BAD = Meta::attributes(<.{ a: int }>, <str>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "meta let BAD = Meta::attributes(<.{ a: int }.a>, <str>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "meta let BAD = Meta::default_value(<.{ a: int }>, \"a\")\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "meta let BAD = Meta::fields(<(int, str)>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "meta let BAD = Meta::field_keys(<int>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "meta let BAD = Meta::tuple_arity(<.{ a: int }>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "type sum Color { Red; Blue }\nmeta let BAD = Meta::attributes(<Color::[\"Missing\"]>, <str>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "sub Secret { pub type(sub) nom Hidden(.{ x: int }) }\nmeta let BAD = Meta::fields(<Secret::Hidden>)\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0308,
        ),
    ] {
        let mut pkg = VirtualPackage::new(Unit::Bin);
        pkg.insert(pkg.entry.clone(), src.as_bytes().to_vec());
        let checked = Driver.check(&pkg, stage);
        assert!(
            checked
                .result
                .diagnostics
                .iter()
                .any(|d| d.code == Some(code)),
            "expected {code:?} at {stage:?} for `{src}`, got {:?}",
            checked.result.diagnostics
        );
    }
    Ok(())
}
