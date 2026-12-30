use lang_access::iface::Interface;
use lang_driver::Driver;
use lang_test::{Stage, Unit, VirtualPackage};

#[test]
fn hidden_clone_restrictions_survive_separate_compilation() {
    let source = b"pub linear type(sub) nom Parcel(.{ cont: Ctl<fn() -> ()> })";
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/vault.ril".into();
    library.insert(library.entry.clone(), source.to_vec());
    let interface = Driver.interface(&library).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/vault.ril", source.as_slice()),
        ("library/vault.rili", interface.as_slice()),
    ] {
        let mut client = VirtualPackage::new(Unit::Lib);
        client.insert(mount.into(), bytes.to_vec());
        client.insert(
            client.entry.clone(),
            b"use library/vault\nref fn duplicate(ref value: Vault::Parcel) -> Vault::Parcel { clone(ref value) }"
                .to_vec(),
        );
        let checked = Driver.check(&client, Stage::Type);
        assert_eq!(
            checked.result.diagnostics.len(),
            1,
            "{mount}: {:?}",
            checked.result.diagnostics
        );
        assert_eq!(
            checked.result.diagnostics[0].code,
            Some(lang_source::diag::Code::E0530),
            "{mount}"
        );
    }
}

#[test]
fn generic_clone_domain_survives_separate_compilation() {
    let source = b"pub fn duplicate<T: []int>(value: T) -> new T { clone(value) }";
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/copy.ril".into();
    library.insert(library.entry.clone(), source.to_vec());
    let interface = Driver.interface(&library).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/copy.ril", source.as_slice()),
        ("library/copy.rili", interface.as_slice()),
    ] {
        for (ty, ret, expected) in [
            ("[]int", "new []int", None),
            ("int", "int", Some(lang_source::diag::Code::E0306)),
        ] {
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert(
                client.entry.clone(),
                format!(
                    "use library/copy\nfn run(value: {ty}) -> {ret} {{ Copy::duplicate(value) }}"
                )
                .into_bytes(),
            );
            let checked = Driver.check(&client, Stage::Type);
            let codes: Vec<_> = checked.result.diagnostics.iter().map(|d| d.code).collect();
            let expected: Vec<_> = expected.into_iter().map(Some).collect();
            assert_eq!(codes, expected, "{mount} with {ty}");
        }
    }
}

#[test]
fn transferred_snapshot_requirements_survive_separate_compilation() {
    use lang_access::{Coordinate, SnapshotInput};
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ var ^mut item: Cell }
pub type sum Out { Frozen(Shelf); Count(int) }
pub fn freeze(new input: Shelf) -> new Out { Out::Frozen(input) }
pub fn replace(new input: Shelf) -> new Out {
    input.item = ^mut Cell.{ var count: 42 }
    Out::Frozen(input)
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/snapshot.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let interface = Driver.interface(&provider).unwrap().encode().unwrap();
    let decoded = Interface::decode(&interface).unwrap();
    for (name, replaced) in [
        ("freeze", Vec::new()),
        ("replace", vec![vec![Coordinate::Field("item".into())]]),
    ] {
        let export = &decoded.functions[&format!("pkg/snapshot.ril::{name}")];
        let expected = [SnapshotInput {
            formal: 0,
            path: Vec::new(),
            replaced,
        }];
        assert_eq!(export.summary.snapshot_inputs, expected);
        for row in &export.domain {
            assert_eq!(row.summary.snapshot_inputs, expected);
        }
    }
    for (mount, bytes) in [
        ("library/snapshot.ril", source.as_slice()),
        ("library/snapshot.rili", interface.as_slice()),
    ] {
        for (name, alias, accepted) in [
            ("freeze", "live", false),
            ("freeze", "Snapshot::Cell.{ var count: 1 }", true),
            ("replace", "live", true),
        ] {
            let client_source = format!(
                "use library/snapshot
fn run() -> int {{
    let mut live = Snapshot::Cell.{{ var count: 1 }}
    live.count += 1
    let transform = Snapshot::{name}
    let frozen = transform(Snapshot::Shelf.{{ var ^mut item: {alias} }})
    live.count += 8
    match frozen {{ Snapshot::Out::Frozen(s) -> s.item.count + live.count; Snapshot::Out::Count(n) -> n + live.count }}
}}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert(client.entry.clone(), client_source.into_bytes());
            if accepted {
                assert!(Driver.analyze(&client).is_ok(), "{mount} {name} {alias}");
            } else {
                let diagnostics = Driver.analyze(&client).err().unwrap();
                assert_eq!(
                    diagnostics.len(),
                    1,
                    "{mount} {name} {alias}: {diagnostics:?}"
                );
                assert_eq!(diagnostics[0].code, Some(Code::E0535));
            }
        }
    }
}

#[test]
fn snapshot_callback_arguments_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ var ref item: Cell }
pub type sum Out { Frozen(Shelf); Count(int) }
pub ref fn apply(action: fn(new Shelf) -> new Out, ref item: Cell) -> int {
    let _ = action(Shelf.{ var ref item })
    0
}
pub fn apply_fresh(action: fn(new Shelf) -> new Out) -> int {
    let _ = action(Shelf.{ var ref item: Cell.{ var count: 42 } })
    0
}
pub ref fn replace_then_apply(action: fn(new Shelf) -> new Out, ref item: Cell) -> int {
    let _ = action({
        let mut shelf = Shelf.{ var ref item }
        shelf.item = ref Cell.{ var count: 42 }
        shelf
    })
    0
}
pub fn apply_via(action: fn(via Shelf) -> int, via source: Shelf) -> int {
    action(source)
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/snapshot.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let interface = Driver.interface(&provider).unwrap().encode().unwrap();
    let decoded = Interface::decode(&interface).unwrap();
    let [invocation] = decoded.functions["pkg/snapshot.ril::apply"]
        .summary
        .snapshot_calls
        .as_slice()
    else {
        panic!("the callback invocation must be published");
    };
    assert_eq!(invocation.receiver.parameter, 0);
    assert!(
        invocation.arguments[0]
            .graph
            .members
            .iter()
            .any(|(_, member)| member
                .roots
                .iter()
                .any(|r| r.source.as_ref().is_some_and(|s| s.parameter == 1)))
    );

    for (mount, bytes) in [
        ("library/snapshot.ril", source.as_slice()),
        ("library/snapshot.rili", interface.as_slice()),
    ] {
        for (call_expr, accepted) in [
            ("Snapshot::apply(count, ref live)", true),
            ("Snapshot::apply(freeze, ref live)", false),
            ("Snapshot::apply_fresh(freeze)", true),
            ("Snapshot::replace_then_apply(freeze, ref live)", true),
            (
                "Snapshot::apply_via(count_via, Snapshot::Shelf.{ var ref item: live })",
                true,
            ),
            (
                "Snapshot::apply_via(count_via, Snapshot::Shelf.{ var ref item: Snapshot::Cell.{ var count: 42 } })",
                true,
            ),
        ] {
            let client_source = format!(
                "use library/snapshot
fn count(new source: Snapshot::Shelf) -> new Snapshot::Out {{ Snapshot::Out::Count(source.item.count) }}
fn count_via(via source: Snapshot::Shelf) -> int {{ source.item.count }}
fn freeze(new source: Snapshot::Shelf) -> new Snapshot::Out {{ Snapshot::Out::Frozen(source) }}
fn run() -> int {{
    let mut live = Snapshot::Cell.{{ var count: 1 }}
    live.count += 1
    let cnt = {call_expr}
    live.count += 8
    cnt + live.count
}}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert(client.entry.clone(), client_source.into_bytes());
            match (accepted, Driver.analyze(&client)) {
                (true, Ok(_)) => {}
                (false, Err(diagnostics)) => {
                    assert_eq!(diagnostics.len(), 1, "{mount} {call_expr}: {diagnostics:?}");
                    assert_eq!(diagnostics[0].code, Some(Code::E0535));
                }
                (true, Err(diagnostics)) => panic!("{mount} {call_expr}: {diagnostics:?}"),
                (false, Ok(_)) => panic!("{mount} accepted {call_expr}"),
            }
        }
    }
}

#[test]
fn private_snapshot_providers_survive_nested_callbacks_across_an_interface() {
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ ref item: Cell }
pub type sum Out { Frozen(Shelf); Count(int) }
pub type Leaf = fn(new Shelf) -> Out
pub type Relay = fn(Leaf, ref Cell) -> int
fn freeze(new shelf: Shelf) -> new Out { Out::Frozen(shelf) }
ref fn relay(action: Leaf, ref cell: Cell) -> int {
    let _ = action(Shelf.{ ref item: cell })
    0
}
pub ref fn supply(action: fn(Relay, Leaf, ref Cell) -> int, ref cell: Cell) -> int {
    action(relay, freeze, ref cell)
}
pub ref fn supply_closure(action: fn(Leaf, ref Cell) -> int, ref cell: Cell) -> int {
    action(\new input: Shelf -> Out::Frozen(input), ref cell)
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/snapshot.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let interface = Driver.interface(&provider).unwrap();
    assert_eq!(interface.functions.len(), 2);
    let contracts = &interface.functions["pkg/snapshot.ril::supply"]
        .summary
        .snapshot_providers;
    assert_eq!(contracts.len(), 2);
    assert!(contracts.iter().any(|provider| provider.inputs.len() == 1));
    assert!(contracts.iter().any(|provider| provider.calls.len() == 1));
    let interface = interface.encode().unwrap();

    for (mount, bytes) in [
        ("library/snapshot.ril", source.as_slice()),
        ("library/snapshot.rili", interface.as_slice()),
    ] {
        let mut client = VirtualPackage::new(Unit::Lib);
        client.insert(mount.into(), bytes.to_vec());
        client.insert(client.entry.clone(), br#"
use library/snapshot
fn test() -> new Snapshot::Out { Snapshot::freeze(Snapshot::Shelf.{ ref item: Snapshot::Cell.{ var count: 42 } }) }
"#.to_vec());
        let diagnostics = Driver.analyze(&client).err().unwrap();
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.code == Some(Code::E0201))
        );
        for (method, callable) in [("supply", "forward"), ("supply_closure", "dispatch")] {
            for (accepted, body) in [
                (
                    false,
                    format!(
                        "let mut live = Snapshot::Cell.{{ var count: 1 }}
    live.count += 1
    let count = Snapshot::{method}({callable}, ref live)
    live.count += 8
    count + live.count"
                    ),
                ),
                (
                    true,
                    format!(
                        "let mut fresh = Snapshot::Cell.{{ var count: 42 }}
    fresh.count += 1
    Snapshot::{method}(dispatch_fresh, ref fresh)"
                    ),
                ),
            ] {
                let source = format!(
                    "use library/snapshot
type Leaf = fn(new Snapshot::Shelf) -> Snapshot::Out
ref fn dispatch(action: Leaf, ref cell: Snapshot::Cell) -> int {{ let _ = action(Snapshot::Shelf.{{ ref item: cell }}); 0 }}
ref fn dispatch_fresh(action: Leaf, ref _cell: Snapshot::Cell) -> int {{ let _ = action(Snapshot::Shelf.{{ ref item: Snapshot::Cell.{{ var count: 42 }} }}); 0 }}
ref fn forward(relay: fn(Leaf, ref Snapshot::Cell) -> int, action: Leaf, ref cell: Snapshot::Cell) -> int {{
    relay(action, ref cell)
}}
fn test() -> int {{
    {body}
}}"
                );
                if method == "supply" && accepted {
                    let source = "use library/snapshot
type Leaf = fn(new Snapshot::Shelf) -> Snapshot::Out
ref fn forward_fresh(_relay: fn(Leaf, ref Snapshot::Cell) -> int, action: Leaf, ref _cell: Snapshot::Cell) -> int {
    let _ = action(Snapshot::Shelf.{ ref item: Snapshot::Cell.{ var count: 42 } })
    0
}
fn test() -> int {
    let mut fresh = Snapshot::Cell.{ var count: 42 }
    fresh.count += 1
    Snapshot::supply(forward_fresh, ref fresh)
}"
                    .to_string();
                    let mut client = VirtualPackage::new(Unit::Lib);
                    client.insert(mount.into(), bytes.to_vec());
                    client.insert(client.entry.clone(), source.into_bytes());
                    assert!(Driver.analyze(&client).is_ok(), "{mount} {method} fresh");
                    continue;
                }
                let mut client = VirtualPackage::new(Unit::Lib);
                client.insert(mount.into(), bytes.to_vec());
                client.insert(client.entry.clone(), source.into_bytes());
                match (accepted, Driver.analyze(&client)) {
                    (true, Ok(_)) => {}
                    (false, Err(diagnostics)) => {
                        assert_eq!(diagnostics.len(), 1, "{mount} {method}: {diagnostics:?}");
                        assert_eq!(diagnostics[0].code, Some(Code::E0535));
                    }
                    (true, Err(diagnostics)) => panic!("{mount} {method}: {diagnostics:?}"),
                    (false, Ok(_)) => panic!("{mount} accepted {method} with live"),
                }
            }
        }
    }
}

#[test]
fn callback_snapshot_contracts_can_take_live_inputs_before_constructing_a_graph() {
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type View = .{ ref item: Cell }
pub type sum Out { Frozen(View); Count(int) }
pub type Leaf = fn(new View) -> new Out
fn freeze(new view: View) -> new Out { Out::Frozen(view) }
fn count(new view: View) -> new Out { Out::Count(view.item.count) }
pub ref fn check(action: fn(Leaf, ref Cell) -> int, ref cell: Cell) -> int { action(freeze, ref cell) }
pub ref fn read(action: fn(Leaf, ref Cell) -> int, ref cell: Cell) -> int { action(count, ref cell) }
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/snapshot.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let interface = Driver.interface(&provider).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/snapshot.ril", source.as_slice()),
        ("library/snapshot.rili", interface.as_slice()),
    ] {
        for (method, accepted) in [("read", true), ("check", false)] {
            let source = format!(
                "use library/snapshot
ref fn dispatch(action: Snapshot::Leaf, ref live: Snapshot::Cell) -> int {{
    let _ = action(Snapshot::View.{{ ref item: live }})
    0
}}
fn run() -> int {{
    let mut live = Snapshot::Cell.{{ var count: 1 }}
    live.count += 1
    Snapshot::{method}(dispatch, ref live)
}}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert(client.entry.clone(), source.into_bytes());
            match (accepted, Driver.analyze(&client)) {
                (true, Ok(_)) => {}
                (false, Err(diagnostics)) => {
                    assert_eq!(diagnostics.len(), 1, "{mount} {method}: {diagnostics:?}");
                    assert_eq!(diagnostics[0].code, Some(Code::E0535));
                }
                (true, Err(diagnostics)) => panic!("{mount} {method}: {diagnostics:?}"),
                (false, Ok(_)) => panic!("{mount} accepted {method} with a live view"),
            }
        }
    }
}

#[test]
fn returned_and_stored_snapshot_callables_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ ^mut item: Cell }
pub type sum Out { Frozen(Shelf); Count(int) }
pub type Leaf = fn(new Shelf) -> new Out
pub type Slot = .{ var action: Leaf }
pub type Frame = .{ var action: Leaf, stamp: int }
pub type Writer = fn() &up -> ()
pub type ReadAfter = fn(mut Slot, fn(mut Slot) -> ()) -> Leaf
pub type Controls = .{ ^mut select: Writer, ^mut store: Writer }
fn freeze(new shelf: Shelf) -> new Out { Out::Frozen(shelf) }
fn count(new shelf: Shelf) -> new Out { Out::Count(shelf.item.count) }
fn make_private() -> Leaf { freeze }
fn make_with_private(mk: fn(Leaf) -> Leaf) -> Leaf { mk(freeze) }
pub fn make() -> Leaf { freeze }
pub fn factory() -> fn() -> Leaf { make_private }
pub fn factory_with() -> fn(fn(Leaf) -> Leaf) -> Leaf { make_with_private }
pub fn read() -> Leaf { count }
pub fn nested() -> .{ actions: []Leaf } { let fixed = .{ actions: [freeze] }; fixed }
pub fn identity(action: Leaf) -> Leaf { action }
pub fn from_callback(mk: fn() -> Leaf) -> Leaf { mk() }
pub fn from_callback_with(mk: fn(Leaf) -> Leaf) -> Leaf { mk(freeze) }
pub mut fn install(mut slot: Slot) -> () { slot.action = freeze }
pub mut fn append(mut actions: []Leaf) -> () { Array::push(mut actions, freeze) }
pub ^mut fn appender(^mut actions: []Leaf) &env -> new(^mut actions) Writer {
    \-> Array::push(mut actions, freeze)
}
pub mut fn invoke(mut action: Writer) -> () { action() }
pub mut fn repeat(mut action: Writer, times: int) -> () {
    recur 0..times as i..end {
        if i < end {
            action()
            recur((i + 1)..end)
        }
    }
}
pub mut fn maybe_invoke(mut action: Writer, condition: bool) -> () {
    if condition { action() }
}
pub mut fn reset(mut slot: Slot, setup: fn(mut Slot) -> ()) -> () {
    setup(mut slot)
    slot.action = count
}
pub mut fn reset_then_install(mut slot: Slot, setup: fn(mut Slot) -> ()) -> () {
    slot.action = count
    setup(mut slot)
}
pub mut fn read_after(mut slot: Slot, setup: fn(mut Slot) -> ()) -> Leaf {
    setup(mut slot)
    slot.action
}
pub mut fn read_before(mut slot: Slot, setup: fn(mut Slot) -> ()) -> Leaf {
    let saved = slot.action
    setup(mut slot)
    saved
}
pub mut fn read_between(mut slot: Slot, setup: fn(mut Slot) -> ()) -> Leaf {
    setup(mut slot)
    let saved = slot.action
    slot.action = count
    saved
}
pub mut fn destructure_after(mut slot: Slot, setup: fn(mut Slot) -> ()) -> Leaf {
    setup(mut slot)
    let .{ action } = slot
    action
}
pub mut fn read_either(mut slot: Slot, setup: fn(mut Slot) -> (), flag: bool) -> Leaf {
    let saved = slot.action
    setup(mut slot)
    if flag { saved } else { slot.action }
}
pub mut fn array_after(mut actions: []Leaf, setup: fn(mut []Leaf) -> ()) -> Leaf {
    setup(mut actions)
    if len(ref actions) > 1 { actions[1] } else { count }
}
pub mut fn slice_after(mut actions: []Leaf, setup: fn(mut []Leaf) -> ()) -> Leaf {
    setup(mut actions)
    if len(ref actions) >= 2 {
        let selected = actions[1..2]
        selected[0]
    } else { count }
}
pub mut fn rest_after(mut actions: []Leaf, setup: fn(mut []Leaf) -> ()) -> Leaf {
    setup(mut actions)
    let [_, ..selected] = actions else { panic("missing first") }
    if len(selected) > 0 { selected[0] } else { count }
}
pub fn make_reader() -> ReadAfter {
    \mut slot: Slot, setup: fn(mut Slot) -> () -> { setup(mut slot); slot.action }
}
pub ^mut fn copy_to(^mut slot: Slot, action: Leaf) &env -> new(^mut slot) Writer {
    \-> { slot.action = action }
}
pub ^mut fn controls(^mut slot: Slot, initial: Leaf, next: Leaf) &env -> new(^mut slot) Controls {
    var action: Leaf = count
    action = initial
    Controls.{ ^mut select: \-> { action = next }, ^mut store: \-> { slot.action = action } }
}
pub fn build_array() -> []Leaf {
    let fixed: []Leaf = {
        let mut actions = [count]
        Array::push(mut actions, freeze)
        actions
    }
    fixed
}
pub fn section(actions: []Leaf) -> new []Leaf {
    if len(actions) >= 1 { actions[1..] } else { [] }
}
pub fn one(actions: []Leaf) -> new []Leaf {
    if len(actions) >= 2 { actions[1..2] } else { [] }
}
pub fn stamp(base: Frame) -> Frame { derive(base, d) { d.stamp = 42 } }
pub fn freeze_frame(base: Frame) -> Frame { derive(base, d) { d.action = freeze } }
pub fn read_frame(base: Frame) -> Frame { derive(base, d) { d.action = count } }
"#;
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/snapshot.ril".into();
    library.insert(library.entry.clone(), source.to_vec());
    let interface = Driver.interface(&library).unwrap().encode().unwrap();
    let wrapper = br#"
use library/snapshot
pub mut fn invoke(mut action: Snapshot::Writer) -> () { Snapshot::invoke(mut action) }
pub mut fn read_after(mut slot: Snapshot::Slot, install: fn(mut Snapshot::Slot) -> ()) -> Snapshot::Leaf {
    Snapshot::read_after(mut slot, install)
}
pub ^mut fn appender(^mut actions: []Snapshot::Leaf) &env -> new(^mut actions) Snapshot::Writer {
    Snapshot::appender(^mut actions)
}
pub ^mut fn copy_to(^mut slot: Snapshot::Slot, action: Snapshot::Leaf) &env -> new(^mut slot) Snapshot::Writer {
    Snapshot::copy_to(^mut slot, action)
}
pub ^mut fn controls(^mut slot: Snapshot::Slot, initial: Snapshot::Leaf, next: Snapshot::Leaf) &env -> new(^mut slot) Snapshot::Controls {
    Snapshot::controls(^mut slot, initial, next)
}
"#;
    let mut forwarding = VirtualPackage::new(Unit::Lib);
    forwarding.entry = "pkg/forwarding.ril".into();
    forwarding.insert(forwarding.entry.clone(), wrapper.to_vec());
    forwarding.insert("library/snapshot.rili".into(), interface.clone());
    let forwarded = Driver.interface(&forwarding).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/snapshot.ril", source.as_slice()),
        ("library/snapshot.rili", interface.as_slice()),
    ] {
        for (pick, freezing) in [
            ("Snapshot::make()", true),
            ("Snapshot::factory()()", true),
            ("Snapshot::factory_with()(keep)", true),
            ("Snapshot::read()", false),
            (
                "{ let xs = Snapshot::nested().actions; if len(xs) > 0 { xs[0] } else { count } }",
                true,
            ),
            (
                "{ let xs = Snapshot::build_array(); if len(xs) > 0 { xs[0] } else { count } }",
                false,
            ),
            (
                "{ let xs = Snapshot::build_array(); if len(xs) > 1 { xs[1] } else { count } }",
                true,
            ),
            (
                "{ let xs = Snapshot::section([count, freeze]); if len(xs) > 0 { xs[0] } else { count } }",
                true,
            ),
            (
                "{ let xs = Snapshot::section([freeze, count]); if len(xs) > 0 { xs[0] } else { count } }",
                false,
            ),
            (
                "{ let xs = Snapshot::one([freeze, count, freeze]); if len(xs) > 0 { xs[0] } else { count } }",
                false,
            ),
            (
                "{ let xs = Snapshot::one([count, freeze, count]); if len(xs) > 0 { xs[0] } else { count } }",
                true,
            ),
            (
                "{ let mut actions = [count]; let ^mut append = Snapshot::appender(^mut actions); append(); if len(ref actions) > 0 { actions[0] } else { count } }",
                false,
            ),
            (
                "{ let mut actions = [count]; let ^mut append = Snapshot::appender(^mut actions); append(); if len(ref actions) > 1 { actions[1] } else { count } }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: freeze }; let ^mut store = Snapshot::copy_to(^mut slot, count); store(); slot.action }",
                false,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; let ^mut store = Snapshot::copy_to(^mut slot, freeze); store(); slot.action }",
                true,
            ),
            (
                "{ let mut actions = [count]; let ^mut append = Forwarding::appender(^mut actions); append(); if len(ref actions) > 1 { actions[1] } else { count } }",
                true,
            ),
            (
                "{ let mut actions = [count]; let mut append = Snapshot::appender(^mut actions); Forwarding::invoke(mut append); if len(ref actions) > 1 { actions[1] } else { count } }",
                true,
            ),
            (
                "{ let mut actions = [count]; let mut append = Snapshot::appender(^mut actions); Snapshot::repeat(mut append, 1); if len(ref actions) > 1 { actions[1] } else { count } }",
                true,
            ),
            (
                "{ let mut actions = [count]; let mut append = Snapshot::appender(^mut actions); Snapshot::maybe_invoke(mut append, true); if len(ref actions) > 1 { actions[1] } else { count } }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::reset(mut slot, install); slot.action }",
                false,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::reset_then_install(mut slot, install); slot.action }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::read_after(mut slot, install) }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: freeze }; Snapshot::read_after(mut slot, clear) }",
                false,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::read_before(mut slot, install) }",
                false,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::read_between(mut slot, install) }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::destructure_after(mut slot, install) }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: freeze }; Snapshot::read_either(mut slot, clear, true) }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Forwarding::read_after(mut slot, install) }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: freeze }; Forwarding::read_after(mut slot, clear) }",
                false,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::make_reader()(mut slot, install) }",
                true,
            ),
            (
                "{ let mut actions = [count]; Snapshot::array_after(mut actions, Snapshot::append) }",
                true,
            ),
            (
                "{ let mut actions = [count]; Snapshot::slice_after(mut actions, Snapshot::append) }",
                true,
            ),
            (
                "{ let mut actions = [count]; Snapshot::rest_after(mut actions, Snapshot::append) }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: freeze }; let ^mut store = Forwarding::copy_to(^mut slot, count); store(); slot.action }",
                false,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; let mut controls = Snapshot::controls(^mut slot, count, freeze); controls.select(); controls.store(); slot.action }",
                true,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: freeze }; let mut controls = Forwarding::controls(^mut slot, freeze, count); controls.select(); controls.store(); slot.action }",
                false,
            ),
            (
                "{ let mut first = Snapshot::Slot.{ var action: count }; let mut second = Snapshot::Slot.{ var action: count }; let mut controls = Snapshot::controls(^mut first, count, freeze); let mut other = Snapshot::controls(^mut second, count, freeze); controls.select(); controls.store(); other.store(); second.action }",
                false,
            ),
            (
                "{ let mut actions = [count]; Snapshot::append(mut actions); if len(ref actions) > 0 { actions[0] } else { count } }",
                false,
            ),
            (
                "{ let mut actions = [count]; Snapshot::append(mut actions); if len(ref actions) > 1 { actions[1] } else { count } }",
                true,
            ),
            ("Snapshot::identity(freeze)", true),
            ("Snapshot::identity(count)", false),
            ("Snapshot::from_callback(make)", true),
            ("Snapshot::from_callback_with(keep)", true),
            (
                "Snapshot::stamp(Snapshot::Frame.{ var action: freeze, stamp: 1 }).action",
                true,
            ),
            (
                "{ let base: Snapshot::Frame = { let mut draft_base = Snapshot::Frame.{ var action: freeze, stamp: 1 }; draft_base.action = count; draft_base }; Snapshot::freeze_frame(base).action }",
                true,
            ),
            (
                "{ let base: Snapshot::Frame = { let mut draft_base = Snapshot::Frame.{ var action: count, stamp: 1 }; draft_base.action = freeze; draft_base }; Snapshot::read_frame(base).action }",
                false,
            ),
            (
                "{ let mut slot = Snapshot::Slot.{ var action: count }; Snapshot::install(mut slot); slot.action }",
                true,
            ),
        ] {
            for (item, live) in [("live", true), ("Snapshot::Cell.{ var count: 42 }", false)] {
                let source = format!(
                    "use library/snapshot
use relay/forwarding
fn freeze(new shelf: Snapshot::Shelf) -> new Snapshot::Out {{ Snapshot::Out::Frozen(shelf) }}
fn count(new shelf: Snapshot::Shelf) -> new Snapshot::Out {{ Snapshot::Out::Count(shelf.item.count) }}
fn make() -> Snapshot::Leaf {{ freeze }}
fn keep(action: Snapshot::Leaf) -> Snapshot::Leaf {{ action }}
mut fn install(mut slot: Snapshot::Slot) -> () {{ slot.action = freeze }}
mut fn clear(mut slot: Snapshot::Slot) -> () {{ slot.action = count }}
fn observe() -> int {{
    let mut live = Snapshot::Cell.{{ var count: 1 }}
    live.count += 1
    let action = {pick}
    let _ = action(Snapshot::Shelf.{{ ^mut item: {item} }})
    live.count += 8
    live.count
}}"
                );
                let mut client = VirtualPackage::new(Unit::Lib);
                client.insert(mount.into(), bytes.to_vec());
                client.insert("relay/forwarding.rili".into(), forwarded.clone());
                client.insert(client.entry.clone(), source.into_bytes());
                let accepted = !freezing || !live;
                match (accepted, Driver.analyze(&client)) {
                    (true, Ok(_)) => {}
                    (false, Err(diagnostics)) => {
                        assert_eq!(
                            diagnostics.len(),
                            1,
                            "{mount} {pick} {item}: {diagnostics:?}"
                        );
                        assert_eq!(diagnostics[0].code, Some(Code::E0535));
                    }
                    (true, Err(diagnostics)) => panic!("{mount} {pick} {item}: {diagnostics:?}"),
                    (false, Ok(_)) => panic!("{mount} accepted {pick} with {item}"),
                }
            }
        }
    }
}

#[test]
fn opaque_new_and_omitted_plain_return_sources_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub type nom Boxed(.{ items: []int })
pub type Wrap = .{ var tag: int, items: []int }
let global_items = [1, 2, 3]
pub fn wrap_global() -> new Wrap {
    Wrap.{ var tag: 0, items: global_items }
}
pub fn wrap_plain(xs: []int) -> new Wrap {
    Wrap.{ var tag: 0, items: xs }
}
pub fn wrap_plain_nominal(b: Boxed) -> new Wrap {
    Wrap.{ var tag: 0, items: b._.items }
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/opaque.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let interface = Driver.interface(&provider).unwrap().encode().unwrap();
    let decoded = Interface::decode(&interface).unwrap();
    let wrap_global = &decoded.functions["pkg/opaque.ril::wrap_global"];
    assert!(
        wrap_global
            .summary
            .return_allocations
            .iter()
            .any(|alloc| alloc.opaque_new || (!alloc.new && !alloc.path.is_empty())),
        "wrap_global should publish opaque_new or non-new allocation on embedded global_items member: {:?}",
        wrap_global.summary.return_allocations
    );
    let wrap_plain = &decoded.functions["pkg/opaque.ril::wrap_plain"];
    assert_eq!(wrap_plain.summary.return_sources.len(), 1);

    for (mount, bytes) in [
        ("library/opaque.ril", source.as_slice()),
        ("library/opaque.rili", interface.as_slice()),
    ] {
        for (name, call) in [
            ("global", "Opaque::wrap_global()"),
            ("plain", "Opaque::wrap_plain([1, 2])"),
            (
                "plain_nominal",
                "Opaque::wrap_plain_nominal(Opaque::Boxed::(.{ items: [1, 2] }))",
            ),
        ] {
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert(
                client.entry.clone(),
                format!(
                    "use library/opaque\nfn bad() -> int {{\n    let mut w: .{{ var tag: int, mut items: []int }} = {call}\n    Array::push(mut w.items, 9)\n    w.items[0]\n}}\n"
                )
                .into_bytes(),
            );
            let checked = Driver.check(&client, Stage::Access);
            assert!(
                checked
                    .result
                    .diagnostics
                    .iter()
                    .any(|d| d.code == Some(Code::E0522)),
                "{mount} ({name}): {:?}",
                checked.result.diagnostics
            );
        }
    }
}
