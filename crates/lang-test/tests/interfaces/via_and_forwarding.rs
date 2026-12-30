use std::{collections::BTreeSet, fs, path::Path};

use lang_access::iface::{FORMAT_VERSION, Interface};
use lang_driver::Driver;
use lang_test::{Stage, TestDriver, Unit, VirtualPackage};

use super::lean_oracle::query;

#[test]
fn correlated_callback_mode_offers_survive_interface_only_calls() {
    use lang_source::diag::Code;

    let nested_callback_call = |callback| {
        format!(
            "Adapter::visit(Adapter::Node::(.{{
            action: Adapter::observe,
            next: Some(Adapter::Node::(.{{ action: Adapter::{callback}, next: None }}))
        }}))"
        )
    };
    let provider_source = br#"
pub type Cell = .{ var count: int }
mut fn edit(mut writer: Cell, ref reader: Cell) -> () { writer.count += reader.count }
pub mut fn combine(via left: Cell, via right: Cell) -> () { edit(mut left, ref right) }
pub fn dispatch(action: fn(via Cell, via Cell) -> (), flag: bool) -> int {
    let mut left = Cell.{ var count: 1 }
    let mut right = Cell.{ var count: 2 }
    left.count += 1
    right.count += 1
    if flag { action(^mut left, ref right) }
    else { action(mut left, ^mut right) }
    left.count
}
fn forward(action: fn(via Cell, via Cell) -> (), via left: Cell, via right: Cell) -> () {
    action(left, right)
}
pub fn relay(action: fn(via Cell, via Cell) -> (), via left: Cell, via right: Cell, again: bool) -> () {
    if again { relay(action, left, right, false) }
    else { forward(action, left, right) }
}
pub type nom Node(.{ action: fn(via Cell, via Cell) -> (), next: ?Node })
pub fn observe(via left: Cell, via right: Cell) -> () { if left.count != right.count { panic("mismatch") } }
pub fn visit(node: Node) -> int {
    let mut cell = Cell.{ var count: 1 }
    let ^mut alias = cell
    alias.count += 1
    node._.action(^mut cell, ^mut alias)
    match node._.next { Some(tail) -> visit(tail); None -> cell.count }
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/adapter.ril".into();
    provider.insert(provider.entry.clone(), provider_source.to_vec());
    let interface = Driver.interface(&provider).unwrap().encode().unwrap();
    let decoded = Interface::decode(&interface).unwrap();
    assert!(
        decoded
            .functions
            .values()
            .any(|export| export.summary.mode_calls.len() == 2)
    );
    assert!(decoded.functions.values().any(|export| {
        export
            .summary
            .offered_mode_calls()
            .iter()
            .any(|call| call.recursive_path.is_some())
    }));
    for (mount, bytes) in [
        ("library/adapter.ril", provider_source.as_slice()),
        ("library/adapter.rili", interface.as_slice()),
    ] {
        for (call, accepted) in [
            (
                "Adapter::relay(Adapter::combine, mut left, ^mut right, flag); 0".to_owned(),
                true,
            ),
            (
                "Adapter::relay(Adapter::combine, ^mut left, ^mut right, flag); 0".to_owned(),
                false,
            ),
            (nested_callback_call("observe"), true),
            (nested_callback_call("combine"), false),
        ] {
            let source = format!(
                "use library/adapter
fn run(flag: bool) -> int {{
    let value = Adapter::dispatch(Adapter::combine, flag)
    let mut left = Adapter::Cell.{{ var count: 1 }}
    let mut right = Adapter::Cell.{{ var count: 2 }}
    left.count += 1
    right.count += 1
    let checked = {{ {call} }}
    value + left.count + right.count + checked
}}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert(client.entry.clone(), source.into_bytes());
            let result = Driver.analyze(&client);
            match (accepted, result) {
                (true, Err(diagnostics)) => panic!("{mount} {call}: {diagnostics:?}"),
                (false, Err(diagnostics)) => {
                    assert_eq!(diagnostics.len(), 1, "{mount} {call}: {diagnostics:?}");
                    assert_eq!(diagnostics[0].code, Some(Code::E0520));
                }
                (false, Ok(_)) => panic!("{mount} unexpectedly accepted {call}"),
                (true, Ok(_)) => {}
            }
        }
    }
}

#[test]
fn derive_snapshot_domains_survive_interface_only_forwarding() {
    use lang_source::diag::Code;

    // Single-mode `via` constrained solely to Plain by `derive` is rejected with E0550.
    let single_mode_src = br#"
pub type Cell = .{ var count: int }
pub fn root(via base: Cell) -> Cell {
    derive(base, draft) { draft.count += 1 }
}
"#;
    let mut single_pkg = VirtualPackage::new(Unit::Lib);
    single_pkg.entry = "pkg/single.ril".into();
    single_pkg.insert(single_pkg.entry.clone(), single_mode_src.to_vec());
    let single_diags = Driver.interface(&single_pkg).err().unwrap();
    assert!(
        single_diags.iter().any(|d| d.code == Some(Code::E0550)),
        "expected E0550 for single-mode derive via: {single_diags:?}"
    );

    let provider_source = br#"
pub type Cell = .{ var count: int }
pub fn member(via box: .{ via item: Cell, var stamp: int }) -> Cell {
    derive(box.item, draft) { draft.count += 1 }
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/update.ril".into();
    provider.insert(provider.entry.clone(), provider_source.to_vec());
    let published = Driver.interface(&provider).unwrap();
    let domains = |interface: &Interface| {
        let export = interface
            .functions
            .iter()
            .find(|(path, _)| path.rsplit("::").next() == Some("member"))
            .unwrap()
            .1;
        export
            .domain
            .iter()
            .map(|row| row.modes)
            .collect::<BTreeSet<_>>()
    };
    let observed = domains(&published);
    assert_eq!(observed.len(), 8);
    let encoded = published.encode().unwrap();
    for (mount, bytes) in [
        ("library/update.ril", provider_source.as_slice()),
        ("library/update.rili", encoded.as_slice()),
    ] {
        let forwarding = r#"
use library/update
pub fn member(via box: .{ via item: Update::Cell, var stamp: int }) -> Update::Cell {
    Update::member(box)
}
"#;
        let mut client = VirtualPackage::new(Unit::Lib);
        client.insert(mount.into(), bytes.to_vec());
        client.insert(client.entry.clone(), forwarding.as_bytes().to_vec());
        assert_eq!(
            domains(&Driver.interface(&client).unwrap()),
            observed,
            "{mount}"
        );
        for (call, accepted) in [
            ("member(fixed)", true),
            ("member(mut copy)", true),
            ("member(mut live)", false),
        ] {
            let source = format!(
                "{forwarding}
fn run() -> int {{
    let snapshot = Update::Cell.{{ var count: 1 }}
    let fixed = .{{ mut item: Update::Cell.{{ var count: 2 }}, var stamp: 0 }}
    let mut copy = .{{ item: snapshot, var stamp: 0 }}
    let mut live = .{{ mut item: Update::Cell.{{ var count: 3 }}, var stamp: 0 }}
    copy.stamp += 1
    live.stamp += 1
    {call}.count
}}"
            );
            client.insert(client.entry.clone(), source.into_bytes());
            let result = Driver.analyze(&client);
            match (accepted, result) {
                (true, Ok(_)) => {}
                (false, Err(diagnostics)) => {
                    assert!(
                        diagnostics.iter().any(|d| d.code == Some(Code::E0520)),
                        "{mount} {call}: {diagnostics:?}"
                    );
                }
                (_, result) => panic!("{mount} {call}: {:?}", result.err()),
            }
        }
    }
}

#[test]
fn joint_via_restrictions_survive_interface_only_forwarding() {
    use lang_access::Input;
    use lang_source::diag::Code;

    let provider_source = br#"
pub type Cell = .{ var count: int }
mut fn edit(mut writer: Cell, ref reader: Cell) -> () { writer.count += reader.count }
pub mut fn combine(via left: Cell, via right: Cell) -> () { edit(mut left, ref right) }
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/provider.ril".into();
    provider.insert(provider.entry.clone(), provider_source.to_vec());
    let interface = Driver.interface(&provider).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/provider.ril", provider_source.as_slice()),
        ("library/provider.rili", interface.as_slice()),
    ] {
        let relay = r#"
use library/provider
pub mut fn relay(via left: Provider::Cell, via right: Provider::Cell) -> () {
    let combine = Provider::combine
    combine(left, right)
}
"#;
        let mut client = VirtualPackage::new(Unit::Lib);
        client.insert(mount.into(), bytes.to_vec());
        client.insert(client.entry.clone(), relay.as_bytes().to_vec());
        let published = Driver.interface(&client).unwrap();
        let domain = &published.functions.values().next().unwrap().domain;
        assert_eq!(domain.len(), 14);
        for (pair, allowed) in [
            ([Input::Shared, Input::Shared], false),
            ([Input::Mut, Input::Shared], true),
            ([Input::Shared, Input::Ref], true),
        ] {
            assert_eq!(
                domain.iter().any(|row| row.modes == pair),
                allowed,
                "{mount}"
            );
        }
        for (call, allowed) in [
            ("relay(^mut left, ^mut right)", false),
            ("relay(mut left, ^mut right)", true),
        ] {
            let source = format!(
                "{relay}
fn run() -> int {{
    let mut left = Provider::Cell.{{ var count: 1 }}
    let mut other = Provider::Cell.{{ var count: 2 }}
    let ^mut right = other
    right.count += 1
    {call}
    left.count
}}"
            );
            client.insert(client.entry.clone(), source.into_bytes());
            let result = Driver.analyze(&client);
            if allowed {
                assert!(result.is_ok(), "{mount} {call}: {:?}", result.err());
            } else {
                let diagnostics = result.err().expect("shared pair must be rejected");
                assert!(
                    diagnostics.iter().any(|d| d.code == Some(Code::E0520)),
                    "{mount} {call}: {diagnostics:?}"
                );
            }
        }
    }
}

#[test]
fn compound_result_obligations_survive_an_interface_only_boundary() {
    use lang_source::diag::Code;

    let provider_source = br#"
fn get(value: int) -> !<int, str> { Ok(value) }
pub type nom Packet<T>(.{ payload: T })
pub fn packet() -> Packet<!<int, str>> { Packet::(.{ payload: get(1) }) }
pub fn batch() -> new []!<int, str> { [get(1), get(2)] }
pub fn varying_batch(flag: bool) -> new []!<int, str> {
    if flag { [get(1), Err("failed")] } else { [] }
}
pub fn lookup_table() -> new [str: !<int, str>] { ["first": get(1), "second": get(2)] }
pub type Key = .{ id: int }
pub fn all_keys(table: [[]int: int]) -> new [][]int { Map::keys(table) }
pub fn first_key(table: [Key: int]) -> ?Key {
    let ks = Map::keys(table)
    if len(ks) > 0 { Some(ks[0]) } else { None }
}
pub fn snapshot_batch() -> []!<int, str> {
    let snapshot = [get(1), get(2)]
    snapshot
}
pub fn wrapped(flag: bool) -> ?!<int, str> {
    if flag { Some(get(1)) } else { None }
}
pub fn pair() -> (!<int, str>, !<int, str>) { (get(1), get(2)) }
pub fn aliases() -> (!<int, str>, !<int, str>) {
    let shared = get(1)
    (shared, shared)
}
pub fn snapshot_aliases() -> (!<int, str>, !<int, str>) {
    let shared = get(1)
    let snapshot = (shared, shared)
    snapshot
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/fallible.ril".into();
    provider.insert(provider.entry.clone(), provider_source.to_vec());
    let published = Driver.interface(&provider).unwrap();
    assert!(published.functions.values().any(|export| {
        export.summary.return_sources.iter().any(|source| {
            source
                .source_path
                .contains(&lang_access::Coordinate::MapKey)
        })
    }));
    let interface = published.encode().unwrap();
    assert_eq!(
        Interface::decode(&interface).unwrap().format_version,
        FORMAT_VERSION
    );
    for (mount, bytes) in [
        ("library/fallible.ril", provider_source.as_slice()),
        ("library/fallible.rili", interface.as_slice()),
    ] {
        for (body, accepted) in [
            ("let _ = Fallible::packet()", false),
            ("assert(Fallible::packet()._.payload == Ok(1))", true),
            ("let _ = Fallible::batch()", false),
            (
                "let xs = Fallible::batch(); recur 0..len(xs) as i..end { if i < end { match xs[i] { Ok(_) -> (); Err(_) -> () }; recur((i + 1)..end) } }",
                true,
            ),
            (
                "let xs = Fallible::snapshot_batch(); recur 0..len(xs) as i..end { if i < end { match xs[i] { Ok(_) -> (); Err(_) -> () }; recur((i + 1)..end) } }",
                true,
            ),
            (
                "let xs = Fallible::batch(); recur 0..len(xs) as i..end { if i < end { match xs[i] { Ok(_) -> (); Err(_) -> () } } }",
                false,
            ),
            ("let _ = Fallible::varying_batch(flag)", false),
            (
                "let xs = Fallible::varying_batch(flag); recur 0..len(xs) as i..end { if i < end { match xs[i] { Ok(_) -> (); Err(_) -> () }; recur((i + 1)..end) } }",
                true,
            ),
            (
                "let xs = Fallible::varying_batch(flag); recur 0..len(xs) as i..end { if i < end { match xs[i] { Ok(_) -> (); Err(_) -> () } } }",
                false,
            ),
            ("let _ = Fallible::lookup_table()", false),
            (
                "let es = Map::entries(Fallible::lookup_table()); recur 0..len(es) as i..end { if i < end { let (_, item) = es[i]; match item { Ok(_) -> (); Err(_) -> () }; recur((i + 1)..end) } }",
                true,
            ),
            (
                "let es = Map::entries(Fallible::lookup_table()); recur 0..len(es) as i..end { if i < end { let (_, item) = es[i]; match item { Ok(_) -> (); Err(_) -> () } } }",
                false,
            ),
            (
                "let _ = Fallible::first_key([Fallible::Key.{ id: 1 }: 3])",
                true,
            ),
            (
                "match Fallible::wrapped(flag) { Some(_) -> (); None -> () }",
                false,
            ),
            (
                "match Fallible::wrapped(flag) { Some(Ok(_)) -> (); Some(Err(_)) -> (); None -> () }",
                true,
            ),
            (
                "let (first, second) = Fallible::pair(); assert(first == Ok(1))",
                false,
            ),
            (
                "let (first, second) = Fallible::aliases(); assert(first == Ok(1))",
                true,
            ),
            (
                "let (first, second) = Fallible::snapshot_aliases(); assert(first == Ok(1))",
                true,
            ),
        ] {
            let mut client = VirtualPackage::new(Unit::Lib);
            let source = format!(
                "use std/test::assert\nuse library/fallible\nfn run(flag: bool) -> () {{ {body} }}"
            );
            client.insert(client.entry.clone(), source.into_bytes());
            client.insert(mount.into(), bytes.to_vec());
            let diagnostics = Driver.check_stage(&client, Stage::Access).diagnostics;
            let seen: BTreeSet<_> = diagnostics
                .iter()
                .map(|diagnostic| diagnostic.code)
                .collect();
            let expected = if accepted {
                BTreeSet::new()
            } else {
                BTreeSet::from([Some(Code::E0720)])
            };
            assert_eq!(seen, expected, "{mount}, {body}: {diagnostics:?}");
        }
    }
}

#[test]
fn recursive_allocation_graphs_survive_interface_replay() {
    use lang_source::diag::Code;

    let provider_source = br#"
pub type nom Node(.{ var value: int, var ^mut next: ?Node })
pub type Shelf = .{ var mut head: Node }
pub type Pair = .{ var ^mut left: Node, var ^mut right: Node }
pub ^mut fn build(^mut tail: Node, count: int) -> new(^mut tail) Node {
    var ^mut head = tail
    recur 0..count as i..end {
        if i < end {
            let mut node = Node::(.{ var value: i, var ^mut next: Some(^mut head) })
            node._.value += 1
            head = ^mut node
            recur((i + 1)..end)
        }
    }
    head._.value += 1
    Node::(.{ var value: 0, var ^mut next: Some(^mut head) })
}
pub ^mut fn store(mut shelf: Shelf, ^mut tail: Node, count: int) -> () {
    shelf.head = build(^mut tail, count)
}
pub ^mut fn publish(mut pair: Pair, ^mut tail: Node, count: int) -> () {
    let mut head = build(^mut tail, count)
    head._.value += 1
    pair.left = ^mut head
    pair.right = ^mut head
}
pub ^mut fn through(action: fn(via Node) @& -> via Node, ^mut tail: Node, count: int) -> via(action) Node {
    action(build(^mut tail, count))
}
pub ^mut fn relay(action: fn(via Node) @& -> via Node, ^mut tail: Node, count: int) -> via(action) Node {
    through(action, ^mut tail, count)
}
pub ^mut fn choose(action: fn(via Node) @& -> via Node, ^mut tail: Node, count: int, first: bool) -> via(action) Node {
    if first { action(build(^mut tail, count)) } else { action(build(^mut tail, count)) }
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/chain.ril".into();
    provider.insert(provider.entry.clone(), provider_source.to_vec());
    let interface = Driver.interface(&provider).unwrap().encode().unwrap();
    let decoded = Interface::decode(&interface).unwrap();
    let allocations = &decoded.functions["pkg/chain.ril::build"]
        .summary
        .return_allocations;
    assert!(allocations.iter().any(|allocation| {
        allocation.summarized
            && allocations
                .iter()
                .any(|other| allocation.index == other.index && allocation.path != other.path)
    }));
    let updates = &decoded.functions["pkg/chain.ril::publish"]
        .summary
        .storage_updates;
    let [left, right] = updates.as_slice() else {
        panic!("expected both member updates: {updates:?}");
    };
    let root_index = |update: &lang_access::StorageUpdate| {
        update
            .allocations
            .iter()
            .find(|allocation| allocation.path.is_empty())
            .unwrap()
            .index
    };
    assert_eq!(root_index(left), root_index(right));

    for name in ["through", "relay"] {
        let export = &decoded.functions[&format!("pkg/chain.ril::{name}")];
        assert!(!export.domain.is_empty(), "{name}");
        for row in &export.domain {
            let [callback] = row.summary.callback_returns.as_slice() else {
                panic!("missing callback for {name}: {:?}", row.summary);
            };
            let allocations = &callback.arguments[0].allocations;
            assert!(allocations.iter().any(|allocation| {
                allocation.summarized
                    && allocations.iter().any(|other| {
                        allocation.index == other.index && allocation.path != other.path
                    })
            }));
        }
    }
    for row in &decoded.functions["pkg/chain.ril::choose"].domain {
        let [first, second] = row.summary.callback_returns.as_slice() else {
            panic!("expected two syntactic invocations: {:?}", row.summary);
        };
        assert_ne!(first.invocation, second.invocation);
        let shape = |allocs: &[lang_access::ReturnAllocation]| {
            allocs
                .iter()
                .map(|a| (a.path.clone(), a.access, a.new, a.qualified, a.summarized))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            shape(&first.arguments[0].allocations),
            shape(&second.arguments[0].allocations)
        );
    }

    let read_chain = |head: &str, mut read: String, end: &str| {
        for depth in (1..=9).rev() {
            let parent = if depth == 1 {
                head.to_owned()
            } else {
                format!("link{}", depth - 1)
            };
            read = format!(
                "match ref {parent}._.next {{ Some(link{depth}) -> {read}; None -> {end} }}"
            );
        }
        read
    };
    let callback_oracle = std::env::var_os("HORN_ORACLE").map(|oracle| {
        let output = query(&oracle, "callback-graph", b"[[9,0],[9,3]]").unwrap();
        serde_json::from_slice::<[bool; 2]>(&output).unwrap()
    });
    for (path, bytes) in [
        ("library/chain.ril", provider_source.as_slice()),
        ("library/chain.rili", interface.as_slice()),
    ] {
        for (setup, head) in [
            (
                "let mut head = Chain::build(^mut tail, count)\nhead._.value += 1",
                "head",
            ),
            (
                "let mut shelf = Chain::Shelf.{ var mut head: Chain::Node::(.{ var value: 0, var ^mut next: None }) }\nChain::store(mut shelf, ^mut tail, count)",
                "shelf.head",
            ),
            (
                "let mut head = Chain::relay(identity, ^mut tail, count)\nhead._.value += 1",
                "head",
            ),
        ] {
            for (target, spare, expected) in [
                ("tail", "", vec![Some(Code::E0524)]),
                (
                    "spare",
                    "let mut spare = Chain::Node::(.{ var value: 0, var ^mut next: None })",
                    Vec::new(),
                ),
            ] {
                let read = read_chain(head, format!("copy(mut {target}, ref link9)"), "()");
                let source = format!(
                    "use library/chain\n\
                     fn identity(via node: Chain::Node) -> via(node) Chain::Node {{ node }}\n\
                     mut fn copy(mut target: Chain::Node, ref reader: Chain::Node) -> () {{ target._.value = reader._.value }}\n\
                     fn run(count: int) -> () {{\n\
                        let mut tail = Chain::Node::(.{{ var value: 1, var ^mut next: None }})\n\
                        {setup}\n{spare}\n{read}\n\
                     }}"
                );
                let mut client = VirtualPackage::new(Unit::Lib);
                client.insert(client.entry.clone(), source.into_bytes());
                client.insert(path.into(), bytes.to_vec());
                let diagnostics = Driver.check_stage(&client, Stage::Access).diagnostics;
                let codes: Vec<_> = diagnostics
                    .iter()
                    .map(|diagnostic| diagnostic.code)
                    .collect();
                assert_eq!(codes, expected, "{path}, {head}, {target}: {diagnostics:?}");
            }
        }
        let projection = read_chain("head", "link9".into(), "panic(\"short chain\")");
        for (case, (target, spare, expected)) in [
            ("tail", "", vec![Some(Code::E0524)]),
            (
                "spare",
                "let mut spare = Chain::Node::(.{ var value: 0, var ^mut next: None })",
                Vec::new(),
            ),
        ]
        .into_iter()
        .enumerate()
        {
            let source = format!(
                "use library/chain\n\
                 fn project(via head: Chain::Node) -> via(head) Chain::Node {{ {projection} }}\n\
                 mut fn copy(mut target: Chain::Node, ref reader: Chain::Node) -> () {{ target._.value = reader._.value }}\n\
                 fn run(count: int) -> () {{\n\
                    let mut tail = Chain::Node::(.{{ var value: 1, var ^mut next: None }})\n\
                    let ref found = ref Chain::relay(project, ^mut tail, count)\n\
                    {spare}\n\
                    copy(mut {target}, ref found)\n\
                 }}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(client.entry.clone(), source.into_bytes());
            client.insert(path.into(), bytes.to_vec());
            let diagnostics = Driver.check_stage(&client, Stage::Access).diagnostics;
            let codes: Vec<_> = diagnostics
                .iter()
                .map(|diagnostic| diagnostic.code)
                .collect();
            assert_eq!(
                codes, expected,
                "{path}, callback, {target}: {diagnostics:?}"
            );
            if let Some(oracle) = callback_oracle {
                assert_eq!(diagnostics.is_empty(), oracle[case], "{path}, {target}");
            }
        }
        let mut client = VirtualPackage::new(Unit::Lib);
        client.insert(
            client.entry.clone(),
            br#"
use library/chain
mut fn copy(mut target: Chain::Node, ref reader: Chain::Node) -> () { target._.value = reader._.value }
fn run(count: int) -> () {
    let mut tail = Chain::Node::(.{ var value: 1, var ^mut next: None })
    let mut first = Chain::Node::(.{ var value: 2, var ^mut next: None })
    let mut second = Chain::Node::(.{ var value: 3, var ^mut next: None })
    first._.value += 1
    second._.value += 1
    let mut pair = Chain::Pair.{ var ^mut left: first, var ^mut right: second }
    Chain::publish(mut pair, ^mut tail, count)
    copy(mut pair.left, ref pair.right)
}
"#
            .to_vec(),
        );
        client.insert(path.into(), bytes.to_vec());
        let diagnostics = Driver.check_stage(&client, Stage::Access).diagnostics;
        let codes: Vec<_> = diagnostics
            .iter()
            .map(|diagnostic| diagnostic.code)
            .collect();
        assert_eq!(codes, [Some(Code::E0524)], "{path}: {diagnostics:?}");
    }
}

#[test]
fn a_dependency_can_be_checked_using_only_its_published_interface() {
    use lang_source::diag::Code;

    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/store.ril".into();
    provider.insert(
        "pkg/model.ril".into(),
        br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ var ^mut item: Cell }
"#
        .to_vec(),
    );
    provider.insert(
        provider.entry.clone(),
        br#"
use pkg/model
pub type Cell = Model::Cell
pub type Shelf = Model::Shelf
pub type ReadShelf = .{ var ref item: Cell }
pub mut fn store_ref(ref source: Cell, mut shelf: ReadShelf) -> () { shelf.item = source }
pub ^mut fn replace(mut shelf: Shelf, ^mut next: Cell) -> ref(shelf) Cell {
    let ref previous = ref shelf.item
    shelf.item = ^mut next
    previous
}
pub mut fn change(via cell: Cell) -> () { cell.count += 1 }
pub fn identity(via cell: Cell) -> via(cell) Cell { cell }
pub fn never_returns() -> () { panic("ended") }
pub eff Meter { fn read() -> int; fn reset() -> () }
pub fn read_meter() @Meter -> int { Meter::read() }
pub eff Extra { fn record() -> () }
pub eff Extended = Meter + Extra
pub fn read_extended() @Extended -> int { Extra::record(); Meter::read() }
pub eff(sub) SealedTok
pub fn use_sealed(cb: fn() @SealedTok -> int) @SealedTok -> int { cb() }
pub type(sub) nom Handle(.{ id: int })
pub fn open() -> Handle { Handle::(.{ id: 1 }) }
pub fn close(_handle: Handle) @Meter -> () { let _ = Meter::read() }
pub fn apply(action: fn(via Cell) @& -> via Cell, via cell: Cell) -> via(action) Cell { action(cell) }
pub fn observe_after(action: fn(via Cell) @& -> int, via cell: Cell) -> int {
    let result = action(cell)
    result + cell.count
}
pub mut fn change_member(mut shelf: .{ var tag: int, via item: Cell }) -> () { shelf.item.count += 1 }
"#
        .to_vec(),
    );
    let artifact = Driver.interface(&provider).unwrap().encode().unwrap();
    let directory = tempfile::tempdir().unwrap();
    let module = directory.path().join("library");
    let package = directory.path().join("pkg");
    fs::create_dir(&module).unwrap();
    fs::create_dir(&package).unwrap();
    fs::write(module.join("store.rili"), artifact).unwrap();
    let entry = package.join("client.ril");
    let oracle_accepts = std::env::var_os("HORN_ORACLE").map(|oracle| {
        serde_json::from_slice::<bool>(&query(&oracle, "summary-reuse", b"[]").unwrap()).unwrap()
    });
    for (source, expected) in [
        (
            r#"
^mut fn replace_and_read(mut shelf: Store::Shelf, ^mut next: Store::Cell) -> ref(next) Store::Cell {
    let replace = Store::replace
    let ref previous = replace(mut shelf, ^mut next)
    if previous.count < 0 { panic("neg") }
    ref shelf.item
}
fn check_new() -> int {
    let mut received = Store::identity(Store::Cell.{ var count: 41 })
    Store::change(mut received)
    received.count += 1
    received.count
}
"#,
            None,
        ),
        (
            r#"
mut fn relay(ref source: Store::Cell, mut shelf: Store::ReadShelf) -> () {
    Store::store_ref(ref source, mut shelf)
}
"#,
            None,
        ),
        (
            r#"
mut fn relay(mut source: Store::Cell, mut shelf: Store::ReadShelf) -> () {
    source.count += 1
    let store = Store::store_ref
    store(ref source, mut shelf)
}
"#,
            Some(Code::E0604),
        ),
        (
            r#"
^mut fn after_call(mut shelf: Store::Shelf, ^mut next: Store::Cell) -> ref(next) Store::Cell {
    Store::replace(mut shelf, ^mut next)
}
"#,
            Some(Code::E0545),
        ),
        (
            r#"
^mut fn replace_twice(mut shelf: Store::Shelf, ^mut discarded: Store::Cell, ^mut next: Store::Cell) -> () {
    shelf.item = ^mut discarded
    let _ = Store::replace(mut shelf, ^mut next)
}
"#,
            Some(Code::E0527),
        ),
        (
            r#"
ref fn incompatible(ref cell: Store::Cell) -> () { Store::change(ref cell) }
"#,
            Some(Code::E0520),
        ),
        (
            r#"
mut fn unreachable_write(mut cell: Store::Cell) -> () {
    Store::never_returns()
    cell.count += 1
}
"#,
            Some(Code::E0527),
        ),
        (
            r#"
fn read() -> int {
    with Store::Meter::read = \-> 42
    with Store::Extra::record = \-> ()
    let call = Store::read_meter
    call() + Store::read_extended()
}
fn clean() -> () {
    with Store::Meter::read = \-> 42
    let handle = Store::open()
    defer Store::close(handle)
}
"#,
            None,
        ),
        (
            r#"
fn sealed_handle() -> int {
    with Store::SealedTok = .{}
    1
}
"#,
            Some(Code::E0308),
        ),
        (
            r#"
fn read() -> int {
    with Store::Meter::reset = \-> ()
    Store::read_meter()
}
"#,
            Some(Code::E0612),
        ),
        (
            r#"
fn relay(action: fn(via Store::Cell) @& -> via Store::Cell, via cell: Store::Cell) -> via(action) Store::Cell {
    Store::apply(action, cell)
}
fn run() -> int {
    let identity = \via value: Store::Cell -> value
    let mut cell = Store::Cell.{ var count: 40 }
    let ref view = relay(identity, ref cell)
    cell.count += 1
    if view.count != 41 { panic("mismatch") }
    let mut handed = Store::apply(identity, Store::Cell.{ var count: 41 })
    handed.count += 1
    let mut again = Store::apply(Store::identity, Store::Cell.{ var count: handed.count })
    again.count += 1
    again.count
}
"#,
            None,
        ),
        (
            r#"
mut fn change(via cell: Store::Cell) -> via(cell) Store::Cell { cell.count += 1; cell }
ref fn invalid(ref cell: Store::Cell) -> int { Store::apply(change, ref cell).count }
"#,
            Some(Code::E0520),
        ),
        (
            r#"
mut fn relay(mut shelf: .{ var tag: int, via item: Store::Cell }) -> () { Store::change_member(mut shelf) }
fn invalid() -> () {
    let mut shelf = .{ var tag: 0, item: Store::Cell.{ var count: 42 } }
    relay(mut shelf)
}
"#,
            Some(Code::E0520),
        ),
    ] {
        fs::write(&entry, format!("use library/store\n{source}")).unwrap();
        let consumer = lang_driver::load_package(&entry, Unit::Lib).unwrap();
        assert!(!consumer.files.contains_key(Path::new("library/store.ril")));
        assert!(consumer.files.contains_key(Path::new("library/store.rili")));
        assert!(consumer.files.contains_key(Path::new("library/model.rili")));
        let diagnostics = Driver.check_stage(&consumer, Stage::Access).diagnostics;
        if let Some(code) = expected {
            assert!(
                diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.code == Some(code)),
                "{diagnostics:?}"
            );
        } else {
            assert!(diagnostics.is_empty(), "{diagnostics:?}");
            if let Some(accepted) = oracle_accepts {
                assert_eq!(diagnostics.is_empty(), accepted);
            }
        }
    }
}

#[test]
fn wide_via_domains_share_summaries_and_suffixes() {
    let mut package = VirtualPackage::new(Unit::Lib);
    package.entry = "pkg/catalog.ril".into();
    package.insert(
        package.entry.clone(),
        br#"
pub type Item = .{ var count: int }
pub fn total(via a: Item, via b: Item, via c: Item, via d: Item, via e: Item,
             via f: Item, via g: Item, via h: Item, via i: Item) -> int {
    a.count + b.count + c.count + d.count + e.count + f.count + g.count + h.count + i.count
}
"#
        .to_vec(),
    );
    let encoded = Driver.interface(&package).unwrap().encode().unwrap();
    let interface = Interface::decode(&encoded).unwrap();
    let export = &interface.functions["pkg/catalog.ril::total"];
    assert_eq!(export.domain.len(), 5_usize.pow(9));
    assert_eq!(encoded, interface.encode().unwrap());
    assert!(encoded.len() < 10_000);

    let json_encoded = interface.encode_json().unwrap();
    let mut wire: serde_json::Value = serde_json::from_slice(&json_encoded).unwrap();
    let domain = wire
        .pointer_mut("/functions/pkg~1catalog.ril::total/domain")
        .unwrap();
    assert_eq!(domain["summaries"].as_array().unwrap().len(), 1);
    let nodes = domain["nodes"].as_array_mut().unwrap();
    assert_eq!(nodes.len(), 10);
    let root = nodes.last_mut().unwrap();
    let child = root.pointer_mut("/Branch/0/1").unwrap();
    *child = serde_json::json!(9);
    let corrupt = serde_json::to_vec(&wire).unwrap();
    assert!(
        Interface::decode(&corrupt)
            .unwrap_err()
            .contains("invalid via branch reference")
    );
}

#[test]
fn nine_param_via_forwarding_builds_compact_mdd_without_cartesian_explosion() {
    let source = r#"
pub type Box = .{ var value: int }

pub fn pick_first(
    via a: Box,
    via b: Box,
    via c: Box,
    via d: Box,
    via e: Box,
    via f: Box,
    via g: Box,
    via h: Box,
    via i: Box,
) -> via(a) Box {
    let _ = b.value + c.value + d.value + e.value + f.value + g.value + h.value + i.value
    a
}
"#;
    let mut pkg = VirtualPackage::new(Unit::Lib);
    pkg.insert(pkg.entry.clone(), source.as_bytes().to_vec());
    let start = std::time::Instant::now();
    let iface = Driver.interface(&pkg).unwrap();
    let elapsed = start.elapsed();
    assert!(
        elapsed.as_secs_f64() < 2.0,
        "9-param via MDD should compile in milliseconds, took {elapsed:?}"
    );
    let export = iface
        .functions
        .get("pkg/main.ril::pick_first")
        .expect("pick_first export");
    assert_eq!(export.domain.len_u128(), 5_u128.pow(9));
    assert!(export.domain.uses_graph());
    let encoded = iface.encode().unwrap();
    let decoded = Interface::decode(&encoded).unwrap();
    assert!(iface.compare(&decoded).is_empty());
}
