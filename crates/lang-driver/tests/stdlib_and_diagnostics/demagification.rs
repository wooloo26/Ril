use lang_driver::Driver;
use lang_source::diag::Code;
use lang_test::{Stage, Unit, VirtualPackage};

use super::run_aot;

#[test]
fn de_magification_self_hosted_set_stdlib_convert_compile_error_and_wrapper_syntax()
-> Result<(), String> {
    let source = r#"
use std/test::assert
        use std/io
        eff Ask { fn value() @ctl -> int }

        type nom UserId(int)
        type AliasInt = int
        type nom Marker
        type nom BoxRec(.{ label: str = "def", count: int })
        type(sub) nom SecretTag(str)

        fn make_secret(s: str) -> SecretTag { SecretTag::(s) }
        fn read_secret(t: SecretTag) -> str { t._ }

        meta fn static_stdlib_check() -> int {
            let s_snap: Set<int> = {
                let mut s = Set::from_array([3, 1, 2, 1])
                Set::insert(mut s, 4)
                let _ = Set::remove(mut s, 2)
                s
            }
            let s_items = Set::to_array(s_snap)
            let sum = recur 0..len(s_items) as i..end, 0 as acc {
                if i < end {
                    recur((i + 1)..end, acc + s_items[i])
                } else {
                    acc
                }
            }
            let mut xs = [5, 2, 4, 1, 3]
            Array::sort(mut xs)
            let mut m: [str: int] = ["a": 10, "b": 20]
            Map::insert(mut m, "c", 30)
            let total = sum + xs[0] + (m?["c"] ?? 0) + len(String::split("x,y,z", ",")) + len(Bytes::to_array(bytes"AB"))
            Map::clear(mut m)
            Array::clear(mut xs)
            total + len(ref m) + len(ref xs)
        }

        meta let STATIC_TOTAL = static_stdlib_check()

        fn main() @io -> () {
            with Io::host()
            -- Wrapper vs alias distinction
            let uid = UserId::(7)
            let alias: AliasInt = 7
            let plain: int = alias
            assert(uid._ == plain && Marker._ == ())
            let rec = BoxRec::(.{ count: 2 })
            assert(rec._.label == "def" && rec._.count == 2)
            assert(read_secret(make_secret("ok")) == "ok")

            -- Self-hosted Set + derive + inspect + len + recur
            let s0 = Set::from_array([10, 20])
            let s1 = derive(s0, d) {
                Set::insert(mut d, 30)
                let _ = Set::remove(mut d, 10)
            }
            assert(len(s0) == 2 && in(10, s0) && !in(30, s0))
            assert(len(s1) == 2 && !in(10, s1) && in(30, s1))
            assert(String::repr(s1) == "Set([20, 30])")

            -- Self-hosted Float::to_int_exact
            assert(Float::to_int_exact(3.5) == None)
            assert(Float::to_int_exact(4.0) == Some(4))

            -- Self-hosted Array::sort (including NaN), Map, String, Bytes under Draft too
            let a0 = [3, 1, 2]
            let a1 = derive(a0, d) {
                Array::sort(mut d)
            }
            assert(a0 == [3, 1, 2] && a1 == [1, 2, 3])
            let m0: [str: int] = ["k": 1, "z": 2]
            let m1 = derive(m0, d) {
                Map::clear(mut d)
                Map::insert(mut d, "n", 9)
            }
            assert(len(m0) == 2 && m1?["n"] == Some(9) && Map::keys(m1) == ["n"] && Map::values(m1) == [9])
            assert(String::split("ab", "") == ["", "a", "b", ""])
            assert(String::split("", ",") == [""])
            assert(Bytes::to_array(bytes"AZ") == [65, 90])

            -- First-class Array::remove & ctl effect resumption
            let mut q = [41, 99]
            let head = Array::remove(mut q, 0)
            let result = {
                with @ctl Ask::value = \k -> Ctl::resume(k, head + 1)
                Ask::value()
            }
            assert(result == 42 && q == [99])
            assert(STATIC_TOTAL == 44)
            Io::println("wave-5-ok")
        }
    "#;
    run_aot(source, "wave-5-ok\n")?;

    // compile_error reports E0832 anchored at caller instantiation site with secondary label.
    let compile_err_src = concat!(
        "type fn MustBeInt<T> -> type {\n",
        "    match <T> {\n",
        "        <int> -> <int>\n",
        "        _ -> Meta::compile_error(\"expected int type\")\n",
        "    }\n",
        "}\n",
        "type Bad = MustBeInt<str>\n",
        "fn main() -> () {}\n",
    );
    let mut pkg = VirtualPackage::new(Unit::Bin);
    pkg.insert(pkg.entry.clone(), compile_err_src.as_bytes().to_vec());
    let checked = Driver.check(&pkg, Stage::Type);
    let diag = checked
        .result
        .diagnostics
        .iter()
        .find(|d| d.code == Some(Code::E0832))
        .ok_or_else(|| format!("expected E0832, got {:?}", checked.result.diagnostics))?;
    assert!(
        diag.message.contains("expected int type"),
        "unexpected compile_error message: {}",
        diag.message
    );
    let call_offset = compile_err_src
        .find("MustBeInt<str>")
        .ok_or("missing call site")?;
    let primary = diag.primary.ok_or("missing primary span")?;
    assert_eq!(
        primary.start, call_offset,
        "expected compile_error primary span anchored at caller instantiation site"
    );
    assert!(
        !diag.labels().is_empty(),
        "expected secondary label pointing at compile_error site"
    );

    // Reject `opaque type Bad = int` (no `=` on opaque wrapper) and distinct wrappers `type A int` vs `type B int`.
    for (src, stage, code) in [
        (
            "type Bad = sub int\nfn main() -> () {}\n",
            Stage::Parse,
            Code::E0113,
        ),
        (
            "type nom A(int)\ntype nom B(int)\nfn main() -> () { let _: B = A::(1) }\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "type BadRaw = int._\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "fn main() -> () { let _ = meta Meta::fields(<int>) }\n",
            Stage::Type,
            Code::E0818,
        ),
        (
            "fn main() -> () { let _ = Meta::fields(<int>) }\n",
            Stage::Type,
            Code::E0810,
        ),
        (
            "fn main() -> () { let _ = Meta::type_name(<int>) }\n",
            Stage::Type,
            Code::E0810,
        ),
        (
            "meta[1]\nlet X = 1\nfn main() -> () {}\n",
            Stage::Parse,
            Code::E0708,
        ),
        (
            "fn f(x: int) -> int { meta { if false { x } else { 1 } } }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0814,
        ),
        (
            "fn f() -> str { let _: int = meta { return \"hi\" }; \"ok\" }\nfn main() -> () {}\n",
            Stage::Hir,
            Code::E0707,
        ),
        (
            "fn main() -> () { let _ = meta <int> }\n",
            Stage::Type,
            Code::E0816,
        ),
        (
            "fn main() -> () { let _ = meta (\\x: int -> x) }\n",
            Stage::Type,
            Code::E0816,
        ),
        (
            "fn main() -> () { let mut xs = meta [1, 2]; Array::push(mut xs, 3) }\n",
            Stage::Access,
            Code::E0520,
        ),
        (
            "fn main() -> () { let xs: [mut][]int = meta [[1]]; let _ = xs }\n",
            Stage::Access,
            Code::E0522,
        ),
        (
            "type BadRawUnit = ()._\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "type BadKey = Meta::FieldKey<int>\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0832,
        ),
        (
            "type BadKeyOf = Meta::KeyOf<.{ a: int }>\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0306,
        ),
        (
            "sub Secret { pub type(sub) nom Hidden(int) }\ntype U = Secret::Hidden._\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0308,
        ),
        (
            "sub Secret { pub type(sub) nom Hidden(.{ x: int }) }\ntype K = Meta::FieldKey<Secret::Hidden>\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0308,
        ),
        (
            "type(sub) nom LocalInt(int)\ntype K = Meta::FieldKey<LocalInt>\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0832,
        ),
        (
            "sub Secret { pub type(sub) nom Hook(fn() -> ()) }\nfn f<T |> Meta::Writable>(x: T) -> T { x }\nfn g(h: Secret::Hook) -> Secret::Hook { f(h) }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "type nom Marker\nfn f<T |> Meta::Writable>(x: T) -> T { x }\nfn main() -> () { let _ = f(Marker) }\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "type nom UserId(int)\nfn f<T |> Meta::Writable>(x: T) -> T { x }\nfn main() -> () { let _ = f(UserId::(1)) }\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "fn f<T |> Meta::Writable>(x: T) -> T { x }\nfn g(r: Panic::Report) -> Panic::Report { f(r) }\nfn main() -> () {}\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "type nom PlainRec(.{ x: int })\nfn f<T |> Meta::Writable>(x: T) -> T { x }\nfn main() -> () { let _ = f(PlainRec::(.{ x: 1 })) }\n",
            Stage::Type,
            Code::E0301,
        ),
        (
            "type nom UserId(int)\nfn f<T |> Meta::Composite>(x: T) -> T { x }\nfn main() -> () { let _ = f(UserId::(1)) }\n",
            Stage::Type,
            Code::E0301,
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

    // Positive self-hosted type-function, ._, <_::(let P)>, <_::{ .. }>, & Reflect soundness tests
    let self_hosted_ok = r#"
use std/test::assert
        use std/io

        type nom UserId(int)
        type nom Box<T>(T)
        type nom Marker
        type nom Node(.{ val: int, next: ?Node })
        type(sub) nom LocalRec(.{ host: str })
        sub Secret {
            pub type(sub) nom HiddenWritable(.{ var n: int })
            pub type(sub) nom HiddenComposite(.{ n: int })
            pub type(sub) nom HiddenValue(int)
            pub type(sub) nom Hook(fn() -> ())
            pub linear type(sub) nom Ticket(int)
        }
        type sum Shape { Circle(f64); Rect(f64, f64); Origin }

        fn unwrap_box<T>(b: Box<T>) -> Box<T>._ { b._ }
        fn check_writable<T |> Meta::Writable>(x: T) -> T { x }
        fn check_composite<T |> Meta::Composite>(x: T) -> T { x }
        fn check_len<T |> HasLen>(via x: T) -> int { len(ref x) }
        fn generic_kind<T>(x: Option<T>) -> int {
            let _ = x
            meta assert(Meta::type_kind(<Option<T>>) == Meta::TypeKind::Sum)
            meta assert(Meta::type_kind(<Set<T>>) == Meta::TypeKind::Set)
            meta assert(Meta::is_writable(<Set<T>>))
            meta assert(Meta::is_composite(<Set<T>>))
            meta if <T> == <str> {
                meta Meta::compile_error("unreachable str branch")
            } else {
                meta {
                    recur 1..=4 as i..=end, 0 as sum {
                        if i <= end {
                            recur((i + 1)..=end, sum + i)
                        } else {
                            sum
                        }
                    }
                }
            }
        }

        type fn AnyRecMode<T> -> type {
            match <T> {
                <.{ let _ host: str, .. }> -> <str>
                _ -> <never>
            }
        }
        meta let _ = Meta::assert(<AnyRecMode<.{ var host: str, port: int }>> == <str>)
        meta let _ = Meta::assert(<AnyRecMode<.{ host: str }>> == <str>)
        type fn IsNonEmptyTuple<T> -> type {
            match <T> {
                <(..)> -> <int>
                _ -> <never>
            }
        }
        meta let _ = Meta::assert(<IsNonEmptyTuple<(int, str)>> == <int>)
        meta let _ = Meta::assert(<IsNonEmptyTuple<()>> == <never>)

        type fn InspectNominal<T> -> type {
            match <T> {
                <let N::(let Payload)> -> <(N, Payload)>
                _ -> <never>
            }
        }

        -- <let N::(let P)> captures both outer & payload and respects scope transparency
        meta let _ = Meta::assert(<InspectNominal<UserId>> == <(UserId, int)>)
        meta let _ = Meta::assert(<InspectNominal<Marker>> == <(Marker, ())>)
        meta let _ = Meta::assert(<InspectNominal<LocalRec>> == <(LocalRec, .{ host: str })>)
        meta let _ = Meta::assert(<InspectNominal<Secret::HiddenWritable>> == <never>)

        -- Sum type patterns: <_::{ .. }>, <let S::{ ... }>, exact & partial
        type fn IsSum<T> -> type {
            match <T> {
                <_::{ .. }> -> <bool>
                _ -> <never>
            }
        }
        type fn ExactResult<T> -> type {
            match <T> {
                <let S::{ Ok(let V), Err(let E) }> -> <(S, V, E)>
                _ -> <never>
            }
        }
        type fn HasCircle<T> -> type {
            match <T> {
                <let S::{ Circle(let R), .. }> -> <(S, R)>
                _ -> <never>
            }
        }
        meta let _ = Meta::assert(<IsSum<Shape>> == <bool>)
        meta let _ = Meta::assert(<IsSum<UserId>> == <never>)
        meta let _ = Meta::assert(<ExactResult<Result<int, str>>> == <(Result<int, str>, int, str)>)
        meta let _ = Meta::assert(<ExactResult<Shape>> == <never>)
        meta let _ = Meta::assert(<HasCircle<Shape>> == <(Shape, f64)>)
        meta let _ = Meta::assert(<HasCircle<Option<int>>> == <never>)

        -- 100% self-hosted TypeKind + 4 irreducible primitives
        meta let _ = Meta::assert(Meta::type_kind(<int>) == Meta::TypeKind::Primitive)
        meta let _ = Meta::assert(Meta::type_kind(<()>) == Meta::TypeKind::Unit)
        meta let _ = Meta::assert(Meta::type_kind(<never>) == Meta::TypeKind::Never)
        meta let _ = Meta::assert(Meta::type_kind(<(int, str)>) == Meta::TypeKind::Tuple)
        meta let _ = Meta::assert(Meta::type_kind(<.{ a: int }>) == Meta::TypeKind::Record)
        meta let _ = Meta::assert(Meta::type_kind(<[]int>) == Meta::TypeKind::Array)
        meta let _ = Meta::assert(Meta::type_kind(<[str: int]>) == Meta::TypeKind::Map)
        meta let _ = Meta::assert(Meta::type_kind(<Set<int>>) == Meta::TypeKind::Set)
        meta let _ = Meta::assert(Meta::is_writable(<Set<int>>) && Meta::is_composite(<Set<int>>))
        meta let _ = Meta::assert(Meta::type_kind(<Option<int>>) == Meta::TypeKind::Sum)
        meta let _ = Meta::assert(Meta::type_kind(<UserId>) == Meta::TypeKind::Nominal)
        meta let _ = Meta::assert(Meta::type_kind(<LocalRec>) == Meta::TypeKind::Nominal)
        meta let _ = Meta::assert(Meta::type_kind(<Secret::HiddenWritable>) == Meta::TypeKind::Nominal)
        meta let _ = Meta::assert(Meta::type_kind(<Secret::HiddenComposite>) == Meta::TypeKind::Nominal)
        meta let _ = Meta::assert(Meta::type_kind(<Secret::HiddenValue>) == Meta::TypeKind::Nominal)
        meta let _ = Meta::assert(Meta::type_kind(<Secret::Hook>) == Meta::TypeKind::Nominal)
        meta let _ = Meta::assert(Meta::type_kind(<fn(int) -> int>) == Meta::TypeKind::Fn)
        meta let _ = Meta::assert(Meta::type_kind(<type<int>>) == Meta::TypeKind::Meta)

        meta let _ = Meta::assert(Meta::is_writable(<Secret::HiddenWritable>) && !Meta::is_writable(<Secret::HiddenComposite>) && !Meta::is_writable(<Secret::HiddenValue>))
        meta let _ = Meta::assert(Meta::is_composite(<Secret::HiddenWritable>) && Meta::is_composite(<Secret::HiddenComposite>) && !Meta::is_composite(<Secret::HiddenValue>))
        meta let _ = Meta::assert(!Meta::is_writable(<Secret::Hook>) && !Meta::is_composite(<Secret::Hook>))
        meta let _ = Meta::assert(Meta::is_linear(<Secret::Ticket>) && !Meta::is_linear(<UserId>))

        -- Generalized Derived<T> receiver for third-party sealed container
        sub Custom {
            pub type(sub) nom Queue<T>([]T)
            pub fn empty<T>() -> new Queue<T> { Queue::([]) }
            pub mut fn push<T>(mut q: Queue<T>, item: T) -> () {
                Array::push(mut q._, item)
            }
            pub fn size<T>(via q: Queue<T>) -> int {
                len(ref q._)
            }
        }

        fn main() @io -> () {
            with Io::host()
            -- ._ projection & Meta::FieldKey / HasLen
            let u: UserId._ = 42
            assert(u == 42)
            assert(unwrap_box(Box::(7)) == 7)
            let k: Meta::FieldKey<LocalRec> = "host"
            assert(k == "host")
            let _: Meta::FieldKey<.{ a: int }> = "a"
            let _: Meta::FieldKey<(int, str)> = 0
            let _: Meta::FieldKey<()> = 0

            -- Meta::Composite accepts recursive plain nominals; Meta::Writable accepts writable containers
            let node = check_composite(Node::(.{ val: 1, next: None }))
            assert(node._.val == 1)
            let s = check_writable(Set::from_array([1, 2]))
            assert(check_len(s) == 2)
            let updated = [1, 2] |> derive(d) {
                assert(len(ref d) == 2)
                Array::push(mut d, 3)
            }
            assert(len(updated) == 3)

            -- Third-party opaque Queue<T> inside derive
            let q0: Custom::Queue<int> = {
                let mut q_init: Custom::Queue<int> = Custom::empty()
                Custom::push(mut q_init, 10)
                q_init
            }
            let q1 = derive(q0, d) {
                Custom::push(mut d, 20)
                assert(Custom::size(ref d) == 2)
            }
            assert(Custom::size(q0) == 1 && Custom::size(q1) == 2)

            assert(generic_kind(Some(1)) == 10)
            let spaced = meta (1 + 2) * 3
            assert(spaced == 9)
            let slot = meta Meta::Slot::Var
            let acc = meta Meta::Access::Mut
            assert(slot == Meta::Slot::Var && acc == Meta::Access::Mut)
            Io::println("self-hosted-ok")
        }
    "#;
    run_aot(self_hosted_ok, "self-hosted-ok\n")?;

    // Generalized Derived<T> still enforces E0535 against inserting outer live writers into third-party containers!
    let mut bad_draft_insert = VirtualPackage::new(Unit::Bin);
    bad_draft_insert.insert(
        bad_draft_insert.entry.clone(),
        br#"
sub Custom {
    pub type(sub) nom Bag<T>([mut]T)
    pub fn empty<T>() -> new Bag<T> { Bag::([]) }
    pub mut fn put<T>(mut b: Bag<T>, mut x: T) -> () { Array::push(mut b._, mut x) }
}
type Box = .{ var n: int }
fn main() -> () {
    let mut outer = Box.{ var n: 1 }
    let base: Custom::Bag<Box> = Custom::empty()
    let _ = derive(base, d) {
        Custom::put(mut d, mut outer)
    }
}
"#
        .to_vec(),
    );
    let checked = Driver.check(&bad_draft_insert, Stage::Access);
    assert!(
        checked
            .result
            .diagnostics
            .iter()
            .any(|d| d.code == Some(Code::E0535)),
        "expected E0535 when inserting outer live writer into Derived<Custom::Bag>, got {:?}",
        checked.result.diagnostics
    );

    Ok(())
}
