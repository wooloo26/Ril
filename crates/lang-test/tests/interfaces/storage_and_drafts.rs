use lang_access::iface::Interface;
use lang_driver::Driver;
use lang_test::{Unit, VirtualPackage};

#[test]
fn observed_storage_targets_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ ^mut item: Cell }
pub type sum Out { Frozen(Shelf); Count(int) }
pub type Action = fn(new Shelf) -> new Out
pub type Slot = .{ var action: Action }
pub type Holder = .{ var ^mut slot: Slot }
pub type Swap = fn(mut Holder) -> ()
pub type Edit = fn(mut Holder, Swap) -> ()
pub type Batch = .{ var ^mut items: []Action }
pub type ReplaceBatch = fn(mut Batch) -> ()
pub type Extend = fn() &up -> ()
fn freeze(new shelf: Shelf) -> new Out { Out::Frozen(shelf) }
pub fn count(new shelf: Shelf) -> new Out { Out::Count(shelf.item.count) }
pub mut fn swap(mut holder: Holder) -> () { holder.slot = Slot.{ var action: count } }
mut fn paint(mut slot: Slot) -> () { slot.action = freeze }
pub mut fn write_after(mut holder: Holder, replace: Swap) -> () {
    replace(mut holder)
    holder.slot.action = freeze
}
pub mut fn delegate(mut holder: Holder, replace: Swap) -> () {
    replace(mut holder)
    paint(mut holder.slot)
}
pub mut fn write_saved(mut holder: Holder, replace: Swap) -> () {
    let ^mut saved = holder.slot
    replace(mut holder)
    saved.action = freeze
}
pub mut fn write_between(mut holder: Holder, replace: Swap) -> () {
    replace(mut holder)
    let ^mut saved = holder.slot
    replace(mut holder)
    saved.action = freeze
}
pub fn writer() -> Edit {
    \mut holder: Holder, replace: Swap -> { replace(mut holder); holder.slot.action = freeze }
}
fn one() -> new []Action { [count] }
pub mut fn replace_one(mut batch: Batch) -> () { batch.items = one() }
pub mut fn replace_two(mut batch: Batch) -> () { batch.items = [count, count] }
pub mut fn append_twice(mut batch: Batch, replace: ReplaceBatch) -> () {
    replace(mut batch)
    Array::push(mut batch.items, count)
    Array::push(mut batch.items, freeze)
}
pub mut fn unrelated(mut batch: Batch, replace: ReplaceBatch) -> Action {
    let mut local = [count]
    replace(mut batch)
    Array::push(mut local, count)
    Array::push(mut local, freeze)
    local[1]
}
pub mut fn append_pair(mut items: []Action) -> () {
    Array::push(mut items, count)
    Array::push(mut items, freeze)
}
pub mut fn append_selected(mut items: []Action) -> Action {
    append_pair(mut items)
    if len(ref items) > 1 { items[1] } else { count }
}
pub mut fn append_branch(mut items: []Action, flag: bool) -> () {
    if flag { Array::push(mut items, count) } else { Array::push(mut items, freeze) }
    Array::push(mut items, count)
}
pub mut fn append_fixed(mut items: []Action) -> () {
    loop 0..2 as i..end {
        Array::push(mut items, count)
        recur((i + 1)..end)
    }
    Array::push(mut items, freeze)
}
pub mut fn append_variable(mut items: []Action, times: int) -> () {
    loop 0..times as i..end {
        Array::push(mut items, count)
        recur((i + 1)..end)
    }
    Array::push(mut items, freeze)
}
pub ^mut fn extender(^mut items: []Action) &env -> new(^mut items) Extend {
    \-> { Array::push(mut items, count); Array::push(mut items, freeze) }
}
"#;
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/storage.ril".into();
    library.insert(library.entry.clone(), source.to_vec());
    let interface = Driver.interface(&library).unwrap().encode().unwrap();
    let mut forwarding = VirtualPackage::new(Unit::Lib);
    forwarding.entry = "pkg/forwarding.ril".into();
    forwarding.insert(
        forwarding.entry.clone(),
        br#"
use library/storage
pub mut fn write_after(mut holder: Storage::Holder, replace: Storage::Swap) -> () {
    Storage::write_after(mut holder, replace)
}
pub mut fn write_between(mut holder: Storage::Holder, replace: Storage::Swap) -> () {
    Storage::write_between(mut holder, replace)
}
pub fn writer() -> Storage::Edit { Storage::writer() }
pub mut fn append_twice(mut batch: Storage::Batch, replace: Storage::ReplaceBatch) -> () {
    Storage::append_twice(mut batch, replace)
}
pub mut fn append_pair(mut items: []Storage::Action) -> () { Storage::append_pair(mut items) }
"#
        .to_vec(),
    );
    forwarding.insert("library/storage.rili".into(), interface.clone());
    let forwarded = Driver.interface(&forwarding).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/storage.ril", source.as_slice()),
        ("library/storage.rili", interface.as_slice()),
    ] {
        for (write, target, freezes) in [
            ("Storage::write_after", "holder.slot", true),
            ("Storage::write_after", "original", false),
            ("Storage::delegate", "holder.slot", true),
            ("Storage::write_saved", "holder.slot", false),
            ("Storage::write_saved", "original", true),
            ("Storage::write_between", "holder.slot", false),
            ("Storage::writer()", "holder.slot", true),
            ("Forwarding::write_after", "holder.slot", true),
            ("Forwarding::write_between", "holder.slot", false),
            ("Forwarding::writer()", "holder.slot", true),
        ] {
            let source = format!(
                "use library/storage
use relay/forwarding
fn observe() -> int {{
    let mut original = Storage::Slot.{{ var action: Storage::count }}
    original.action = Storage::count
    let mut holder = Storage::Holder.{{ var ^mut slot: original }}
    {write}(mut holder, Storage::swap)
    let mut live = Storage::Cell.{{ var count: 1 }}
    live.count += 1
    let _ = {target}.action(Storage::Shelf.{{ ^mut item: live }})
    live.count
}}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert("relay/forwarding.rili".into(), forwarded.clone());
            client.insert(client.entry.clone(), source.into_bytes());
            match (freezes, Driver.analyze(&client)) {
                (false, Ok(_)) => {}
                (true, Err(diagnostics)) => {
                    assert_eq!(
                        diagnostics.len(),
                        1,
                        "{mount} {write} {target}: {diagnostics:?}"
                    );
                    assert_eq!(
                        diagnostics[0].code,
                        Some(Code::E0535),
                        "{mount} {write} {target}"
                    );
                }
                (false, Err(diagnostics)) => panic!("{mount} {write} {target}: {diagnostics:?}"),
                (true, Ok(_)) => panic!("{mount} {write} accepted a live view via {target}"),
            }
        }
        for (setup, target, freezes) in [
            (
                "Storage::append_twice(mut batch, Storage::replace_one)",
                "batch.items[0]",
                false,
            ),
            (
                "Storage::append_twice(mut batch, Storage::replace_one)",
                "batch.items[1]",
                false,
            ),
            (
                "Storage::append_twice(mut batch, Storage::replace_one)",
                "batch.items[2]",
                true,
            ),
            (
                "Storage::append_twice(mut batch, Storage::replace_two)",
                "batch.items[2]",
                false,
            ),
            (
                "Storage::append_twice(mut batch, Storage::replace_two)",
                "batch.items[3]",
                true,
            ),
            (
                "Forwarding::append_twice(mut batch, Storage::replace_one)",
                "batch.items[1]",
                false,
            ),
            (
                "Forwarding::append_twice(mut batch, Storage::replace_one)",
                "batch.items[2]",
                true,
            ),
            (
                "let run = Storage::unrelated(mut batch, Storage::replace_one)",
                "run",
                false,
            ),
        ] {
            let source = format!(
                "use library/storage
use relay/forwarding
fn observe() -> int {{
    let mut batch = Storage::Batch.{{ var ^mut items: [Storage::count, Storage::count, Storage::count] }}
    {setup}
    let mut live = Storage::Cell.{{ var count: 1 }}
    live.count += 1
    if len(ref batch.items) > 3 {{
        let _ = {target}(Storage::Shelf.{{ ^mut item: live }})
    }}
    live.count
}}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert("relay/forwarding.rili".into(), forwarded.clone());
            client.insert(client.entry.clone(), source.into_bytes());
            match (freezes, Driver.analyze(&client)) {
                (false, Ok(_)) => {}
                (true, Err(diagnostics)) => {
                    assert_eq!(
                        diagnostics.len(),
                        1,
                        "{mount} {setup} {target}: {diagnostics:?}"
                    );
                    assert_eq!(
                        diagnostics[0].code,
                        Some(Code::E0535),
                        "{mount} {setup} {target}"
                    );
                }
                (false, Err(diagnostics)) => panic!("{mount} {setup} {target}: {diagnostics:?}"),
                (true, Ok(_)) => panic!("{mount} {setup} accepted a live view via {target}"),
            }
        }
        for (setup, target, freezes) in [
            ("Storage::append_pair(mut items)", "items[1]", false),
            ("Storage::append_pair(mut items)", "items[2]", true),
            ("Forwarding::append_pair(mut items)", "items[1]", false),
            ("Forwarding::append_pair(mut items)", "items[2]", true),
            (
                "let selected = Storage::append_selected(mut items)",
                "selected",
                false,
            ),
            (
                "Storage::append_branch(mut items, times > 0)",
                "items[1]",
                true,
            ),
            (
                "Storage::append_branch(mut items, times > 0)",
                "items[2]",
                false,
            ),
            ("Storage::append_fixed(mut items)", "items[2]", false),
            ("Storage::append_fixed(mut items)", "items[3]", true),
            (
                "Storage::append_variable(mut items, times)",
                "items[0]",
                false,
            ),
            (
                "Storage::append_variable(mut items, times)",
                "items[1]",
                true,
            ),
            (
                "let ^mut extend = Storage::extender(^mut items); extend()",
                "items[1]",
                false,
            ),
            (
                "let ^mut extend = Storage::extender(^mut items); extend()",
                "items[2]",
                true,
            ),
        ] {
            let source = format!(
                "use library/storage
use relay/forwarding
fn observe(times: int) -> int {{
    let mut items = [Storage::count]
    {setup}
    let mut live = Storage::Cell.{{ var count: 1 }}
    live.count += 1
    if len(ref items) > 3 {{
        let _ = {target}(Storage::Shelf.{{ ^mut item: live }})
    }}
    live.count
}}"
            );
            let mut client = VirtualPackage::new(Unit::Lib);
            client.insert(mount.into(), bytes.to_vec());
            client.insert("relay/forwarding.rili".into(), forwarded.clone());
            client.insert(client.entry.clone(), source.into_bytes());
            match (freezes, Driver.analyze(&client)) {
                (false, Ok(_)) => {}
                (true, Err(diagnostics)) => {
                    assert_eq!(
                        diagnostics.len(),
                        1,
                        "{mount} {setup} {target}: {diagnostics:?}"
                    );
                    assert_eq!(
                        diagnostics[0].code,
                        Some(Code::E0535),
                        "{mount} {setup} {target}"
                    );
                }
                (false, Err(diagnostics)) => panic!("{mount} {setup} {target}: {diagnostics:?}"),
                (true, Ok(_)) => panic!("{mount} {setup} accepted a live view via {target}"),
            }
        }
    }
}

#[test]
fn clone_rejects_live_callable_state_from_an_imported_factory() {
    use lang_source::diag::Code;

    let source = br#"
pub eff Clock { fn now() -> int; fn tick() -> int }
pub fn now() @Clock -> int { Clock::now() }
pub fn make() &env -> new fn() &up -> int {
    var counter = 0
    counter = 1
    \-> { counter += 1; counter }
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/clock.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let encoded = Driver.interface(&provider).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/clock.ril", source.as_slice()),
        ("library/clock.rili", encoded.as_slice()),
    ] {
        let mut client = VirtualPackage::new(Unit::Lib);
        client.insert(mount.into(), bytes.to_vec());
        client.insert(
            client.entry.clone(),
            b"use library/clock\nfn run() -> () { let mut h = .{ ^mut cb: Clock::make() }; let _ = h.cb(); let _ = clone(ref h) }".to_vec(),
        );
        let diagnostics = Driver.analyze(&client).err().unwrap_or_default();
        assert_eq!(
            diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(),
            [Some(Code::E0530)],
            "{mount}: {diagnostics:?}"
        );
        client.insert(
            client.entry.clone(),
            br#"
use std/test::assert
use library/clock as Provider
fn run() -> () {
    var counter = 0
    with Provider::Clock::tick = \-> { counter += 1; counter }
    with Provider::Clock::now = \-> 42
    let copy = clone([Provider::now])
    assert(copy[0]() == 42 && Provider::Clock::tick() == 1)
}
"#
            .to_vec(),
        );
        assert!(Driver.analyze(&client).is_ok(), "{mount}");
    }
}

#[test]
fn k_iface_no_ctl_params_and_opaque_must_consume_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub linear type(sub) nom Token(.{ k: Ctl<fn() -> ()> })
pub fn make_token(k: Ctl<fn() -> ()>) -> Token { Token::(.{ k }) }
pub fn consume_token(t: Token) -> () {
    let Token::(.{ k }) = t
    Ctl::unwind(k)
}
pub fn with_defer(cb: fn() @.. @no(ctl) -> ()) -> () {
    defer cb()
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/kiface.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let encoded = Driver.interface(&provider).unwrap().encode().unwrap();
    let decoded = Interface::decode(&encoded).unwrap();
    assert!(
        decoded.functions["pkg/kiface.ril::with_defer"]
            .signature
            .contains("@.. @no(ctl)"),
        "expected @.. @no(ctl) in published interface signature: {:?}",
        decoded.functions["pkg/kiface.ril::with_defer"].signature
    );
    for (mount, bytes) in [
        ("library/kiface.ril", source.as_slice()),
        ("library/kiface.rili", encoded.as_slice()),
    ] {
        // 1. Passing a ctl-performing callback to `with_defer` is rejected with E0616.
        let mut client1 = VirtualPackage::new(Unit::Lib);
        client1.insert(mount.into(), bytes.to_vec());
        client1.insert(
            client1.entry.clone(),
            br#"
use library/kiface
eff Yield { fn step() @ctl -> () }
fn bad() @Yield -> () {
    Kiface::with_defer(\-> Yield::step())
}
"#
            .to_vec(),
        );
        let diags1 = Driver.analyze(&client1).err().unwrap_or_default();
        assert!(
            diags1.iter().any(|d| d.code == Some(Code::E0616)),
            "{mount}: expected E0616 for ctl callback in deferred param, got {diags1:?}"
        );

        // 2. Dropping an opaque must-consume `Token` without consuming it is rejected with E0625.
        let mut client2 = VirtualPackage::new(Unit::Lib);
        client2.insert(mount.into(), bytes.to_vec());
        client2.insert(
            client2.entry.clone(),
            br#"
use library/kiface
eff Yield { fn step() @ctl -> () }
fn bad() -> () {
    with @ctl Yield::step = \k -> {
        let t = Kiface::make_token(k)
        let _ = t
        ()
    }
    Yield::step()
}
"#
            .to_vec(),
        );
        let diags2 = Driver.analyze(&client2).err().unwrap_or_default();
        assert!(
            diags2.iter().any(|d| d.code == Some(Code::E0625)),
            "{mount}: expected E0625 for dropped opaque must-consume Token, got {diags2:?}"
        );
    }
}

#[test]
fn clone_replays_callable_constraints_across_interfaces() {
    use lang_access::{StorageStep, StorageTransfer};
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ ^mut item: Cell }
pub type sum Out { Frozen(Shelf); Count(int) }
pub type Action = fn(new Shelf) -> new Out
pub type Pair = .{ item: Cell, var tag: int }
pub fn count(new shelf: Shelf) -> new Out { Out::Count(shelf.item.count) }
pub fn freeze(new shelf: Shelf) -> new Out { Out::Frozen(shelf) }
pub fn duplicate(actions: []Action) -> new []Action { clone(actions) }
pub fn twice(actions: []Action) -> new []Action { duplicate(duplicate(actions)) }
pub fn pair() -> new Pair { clone(Pair.{ item: Cell.{ var count: 1 }, var tag: 0 }) }
pub mut fn append_count(mut actions: []Action) -> () { Array::push(mut actions, count) }
pub mut fn append_freeze(mut actions: []Action) -> () { Array::push(mut actions, freeze) }
pub mut fn after(mut actions: []Action, edit: fn(mut []Action) -> ()) -> new []Action {
    edit(mut actions)
    clone(ref actions)
}
pub fn after_local(edit: fn(mut []Action) -> ()) -> new []Action {
    let mut actions = [count]
    edit(mut actions)
    clone(ref actions)
}
"#;
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/copies.ril".into();
    library.insert(library.entry.clone(), source.to_vec());
    let encoded = Driver.interface(&library).unwrap().encode().unwrap();
    let decoded = Interface::decode(&encoded).unwrap();
    let export = &decoded.functions["pkg/copies.ril::duplicate"];
    assert!(matches!(
        &export.summary.storage_flow,
        Some(StorageTransfer::Paths(paths))
            if matches!(paths.as_slice(), [steps] if matches!(steps.as_slice(), [StorageStep::Clone { .. }]))
    ));

    for (mount, bytes) in [
        ("library/copies.ril", source.as_slice()),
        ("library/copies.rili", encoded.as_slice()),
    ] {
        let mut client = VirtualPackage::new(Unit::Lib);
        client.insert(mount.into(), bytes.to_vec());
        client.insert(
            client.entry.clone(),
            br#"
use library/copies
fn run() -> int {
    let mut pair = Copies::pair()
    pair.tag += 1
    pair.item.count += 1
    pair.tag
}
"#
            .to_vec(),
        );
        let diagnostics = Driver.analyze(&client).err().unwrap_or_default();
        assert_eq!(
            diagnostics.iter().map(|d| d.code).collect::<Vec<_>>(),
            [Some(Code::E0520)],
            "{mount}: {diagnostics:?}"
        );
        for (callback, code) in [("count", None), ("freeze", Some(Code::E0535))] {
            for (copy, index) in [
                (
                    format!("let copied = Copies::twice([Copies::{callback}])"),
                    0,
                ),
                (
                    format!(
                        "let mut actions = [Copies::count]
    let copied = Copies::after(mut actions, Copies::append_{callback})
    Array::push(mut actions, Copies::freeze)"
                    ),
                    1,
                ),
                (
                    format!("let copied = Copies::after_local(Copies::append_{callback})"),
                    1,
                ),
            ] {
                let mut client = VirtualPackage::new(Unit::Lib);
                client.insert(mount.into(), bytes.to_vec());
                client.insert(
                    client.entry.clone(),
                    format!(
                        "use library/copies
fn run() -> int {{
    let mut live = Copies::Cell.{{ var count: 1 }}
    live.count += 1
    {copy}
    if len(copied) > {index} {{
        let _ = copied[{index}](Copies::Shelf.{{ ^mut item: live }})
    }}
    live.count
}}"
                    )
                    .into_bytes(),
                );
                let diagnostics = Driver.analyze(&client).err().unwrap_or_default();
                let actual: Vec<_> = diagnostics.iter().map(|d| d.code).collect();
                let expected: Vec<_> = code.into_iter().map(Some).collect();
                assert_eq!(actual, expected, "{mount} {copy}: {diagnostics:?}");
            }
        }
    }
}

#[test]
fn ordered_draft_updates_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub type Cell = .{ var count: int }
pub type Shelf = .{ ^mut item: Cell }
pub type sum Out { Frozen(Shelf); Count(int) }
pub type Action = fn(new Shelf) -> new Out
pub type Pair = .{ left: []Action, right: []Action }
pub type Update = fn(mut []Action) -> ()
pub type EditItems = fn(mut []Action) -> ()
pub type Slot = .{ var action: Action }
pub type StateUpdate = fn(mut []int) &up -> ()
pub fn count(new shelf: Shelf) -> new Out { Out::Count(shelf.item.count) }
fn freeze(new shelf: Shelf) -> new Out { Out::Frozen(shelf) }
pub mut fn extend(mut left: []Action) -> () {
    Array::push(mut left, count)
    Array::push(mut left, freeze)
}
pub mut fn extend_safe(mut left: []Action) -> () {
    Array::push(mut left, count)
}
pub fn forward(base: Pair, edit: Update) -> Pair { derive(base, draft) { edit(mut draft.left) } }
pub fn twice(base: Pair, first: Update, second: Update) -> Pair {
    forward(forward(base, first), second)
}
mut fn update_draft(mut left: []Action, edit: Update) -> () { edit(mut left) }
pub fn forward_inside(base: Pair, edit: Update) -> Pair {
    derive(base, draft) {
        Array::push(mut draft.left, count)
        update_draft(mut draft.left, edit)
    }
}
pub mut fn append_freeze(mut items: []Action) -> () { Array::push(mut items, freeze) }
mut fn update_items(mut left: []Action, edit: EditItems) -> () {
    Array::push(mut left, count)
    edit(mut left)
}
pub fn forward_items(base: Pair, edit: EditItems) -> Pair {
    derive(base, draft) { update_items(mut draft.left, edit) }
}
pub fn forwarder() -> fn(Pair, Update) -> Pair {
    \base: Pair, edit: Update -> derive(base, draft) { edit(mut draft.left) }
}
pub fn updater(first: Action) -> Update {
    \mut left: []Action -> { Array::push(mut left, first); Array::push(mut left, freeze) }
}
pub fn finished() -> Pair {
    let shared = [count]
    derive(Pair.{ left: shared, right: shared }, draft) { extend(mut draft.left) }
}
pub ^mut fn slot_updater(^mut slot: Slot, action: Action) &env -> new(^mut slot) StateUpdate {
    \mut draft: []int -> { Array::push(mut draft, 2); slot.action = action }
}
pub mut fn edit_slot(mut slot: Slot, action: Action) -> []int {
    derive([1], draft) { Array::push(mut draft, 2); slot.action = action }
}
pub mut fn edit_through(mut slot: Slot, edit: fn(mut Slot) -> ()) -> []int {
    derive([1], draft) { Array::push(mut draft, 2); edit(mut slot) }
}
pub mut fn forward_state(base: []int, mut edit: StateUpdate) -> []int {
    derive(base, draft) { edit(mut draft) }
}
"#;
    let mut library = VirtualPackage::new(Unit::Lib);
    library.entry = "pkg/updates.ril".into();
    library.insert(library.entry.clone(), source.to_vec());
    let interface = Driver.interface(&library).unwrap().encode().unwrap();
    let mut forwarding = VirtualPackage::new(Unit::Lib);
    forwarding.entry = "pkg/forwarding.ril".into();
    forwarding.insert(
        forwarding.entry.clone(),
        br#"
use library/updates
pub fn updater(first: Updates::Action) -> Updates::Update {
    Updates::updater(first)
}
pub fn forward(base: Updates::Pair, edit: Updates::Update) -> Updates::Pair {
    Updates::forward(base, edit)
}
pub ^mut fn slot_updater(^mut slot: Updates::Slot, action: Updates::Action) &env -> new(^mut slot) Updates::StateUpdate {
    Updates::slot_updater(^mut slot, action)
}
"#
        .to_vec(),
    );
    forwarding.insert("library/updates.rili".into(), interface.clone());
    let forwarded = Driver.interface(&forwarding).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/updates.ril", source.as_slice()),
        ("library/updates.rili", interface.as_slice()),
    ] {
        for (update, frozen) in [
            ("derive(base, d) { Updates::extend(mut d.left) }", "left[2]"),
            (
                "derive(base, d) { Updates::updater(Updates::count)(mut d.left) }",
                "left[2]",
            ),
            (
                "derive(base, d) { Forwarding::updater(Updates::count)(mut d.left) }",
                "left[2]",
            ),
            ("Updates::finished()", "left[2]"),
            ("Updates::forward(base, Updates::extend)", "left[2]"),
            ("Forwarding::forward(base, Updates::extend)", "left[2]"),
            ("Updates::forwarder()(base, Updates::extend)", "left[2]"),
            ("Updates::forward_inside(base, Updates::extend)", "left[3]"),
            (
                "Updates::forward_items(base, Updates::append_freeze)",
                "left[2]",
            ),
            (
                "Updates::twice(base, Updates::extend_safe, Updates::extend)",
                "left[3]",
            ),
        ] {
            for (target, freezes) in [("left[1]", false), (frozen, true), ("right[0]", false)] {
                let source = format!(
                    "use library/updates
use relay/forwarding
fn observe() -> int {{
    let shared = [Updates::count]
    let base = Updates::Pair.{{ left: shared, right: shared }}
    let next = {update}
    let mut live = Updates::Cell.{{ var count: len(base.left) }}
    live.count += 1
    if len(next.left) > 3 && len(next.right) > 0 {{
        let _ = next.{target}(Updates::Shelf.{{ ^mut item: live }})
    }}
    live.count
}}"
                );
                let mut client = VirtualPackage::new(Unit::Lib);
                client.insert(mount.into(), bytes.to_vec());
                client.insert("relay/forwarding.rili".into(), forwarded.clone());
                client.insert(client.entry.clone(), source.into_bytes());
                match (freezes, Driver.analyze(&client)) {
                    (false, Ok(_)) => {}
                    (true, Err(diagnostics)) => {
                        assert_eq!(
                            diagnostics.len(),
                            1,
                            "{mount} {update} {target}: {diagnostics:?}"
                        );
                        assert_eq!(
                            diagnostics[0].code,
                            Some(Code::E0535),
                            "{mount} {update} {target}"
                        );
                    }
                    (false, Err(diagnostics)) => {
                        panic!("{mount} {update} {target}: {diagnostics:?}")
                    }
                    (true, Ok(_)) => panic!("{mount} {update} accepted a live view via {target}"),
                }
            }
        }
        for update in [
            "derive([1], d) { let mut u = Updates::slot_updater(^mut slot, {action}); u(mut d) }",
            "derive([1], d) { let mut u = Forwarding::slot_updater(^mut slot, {action}); u(mut d) }",
            "Updates::edit_slot(mut slot, {action})",
            "Updates::edit_through(mut slot, \\mut target: Updates::Slot -> { target.action = {action} })",
            "{ let mut u = Updates::slot_updater(^mut slot, {action}); Updates::forward_state([1], mut u) }",
        ] {
            for (initial, action, freezes) in [
                ("freeze", "Updates::count", false),
                ("Updates::count", "freeze", true),
            ] {
                let update = update.replace("{action}", action);
                let source = format!(
                    "use library/updates
use relay/forwarding
fn freeze(new shelf: Updates::Shelf) -> new Updates::Out {{ Updates::Out::Frozen(shelf) }}
fn observe() -> int {{
    let mut slot = Updates::Slot.{{ var action: {initial} }}
    let numbers = {update}
    let mut live = Updates::Cell.{{ var count: len(numbers) }}
    live.count += 1
    let _ = slot.action(Updates::Shelf.{{ ^mut item: live }})
    live.count
}}"
                );
                let mut client = VirtualPackage::new(Unit::Lib);
                client.insert(mount.into(), bytes.to_vec());
                client.insert("relay/forwarding.rili".into(), forwarded.clone());
                client.insert(client.entry.clone(), source.into_bytes());
                match (freezes, Driver.analyze(&client)) {
                    (false, Ok(_)) => {}
                    (true, Err(diagnostics)) => {
                        assert_eq!(diagnostics.len(), 1, "{mount} {update}: {diagnostics:?}");
                        assert_eq!(diagnostics[0].code, Some(Code::E0535), "{mount} {update}");
                    }
                    (false, Err(diagnostics)) => panic!("{mount} {update}: {diagnostics:?}"),
                    (true, Ok(_)) => panic!("{mount} {update} accepted a live view"),
                }
            }
        }
    }
}

#[test]
fn sealed_portability_and_flat_layout_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
use std/ffi
use std/meta

pub type(sub) nom Leak(Ffi::Handle)

meta[Meta::Owns<T>]
pub type(sub) nom Handle<T>(I64)

pub type(sub) nom OpaqueFlat(.{ x |> U32, y |> U32 })

pub fn check_portable<T |> Meta::Portable>(_x: T) -> () {}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/sealed_meta.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let encoded = Driver.interface(&provider).unwrap().encode().unwrap();
    for (mount, bytes) in [
        ("library/sealed_meta.ril", source.as_slice()),
        ("library/sealed_meta.rili", encoded.as_slice()),
    ] {
        // 1. Scope-invariant `is_flat`, `size_of`, `align_of`, and `is_thread_local` hold across `.rili`.
        let mut client_ok = VirtualPackage::new(Unit::Lib);
        client_ok.insert(mount.into(), bytes.to_vec());
        client_ok.insert(
            client_ok.entry.clone(),
            br#"
use library/sealed_meta
use std/meta

meta let _ = Meta::assert(!Meta::is_portable(<SealedMeta::Leak>))
meta let _ = Meta::assert(Meta::is_portable(<SealedMeta::Handle<int>>))
meta let _ = Meta::assert(!Meta::is_portable(<SealedMeta::Handle<SealedMeta::Leak>>))
meta let _ = Meta::assert(Meta::is_flat(<SealedMeta::OpaqueFlat>))
meta let _ = Meta::assert(Meta::size_of(<SealedMeta::OpaqueFlat>) == 8)
meta let _ = Meta::assert(Meta::align_of(<SealedMeta::OpaqueFlat>) == 4)
"#
            .to_vec(),
        );
        assert!(
            Driver.analyze(&client_ok).is_ok(),
            "{mount}: expected scope-invariant portability/flat layout checks to pass: {:?}",
            Driver.analyze(&client_ok).err()
        );

        // 2. Sealed thread-local `Leak` cannot bypass `Meta::Portable`.
        let mut client_bad = VirtualPackage::new(Unit::Lib);
        client_bad.insert(mount.into(), bytes.to_vec());
        client_bad.insert(
            client_bad.entry.clone(),
            br#"
use library/sealed_meta
use std/meta

fn bad(x: SealedMeta::Leak) -> () {
    SealedMeta::check_portable(x)
}
"#
            .to_vec(),
        );
        let diags = Driver.analyze(&client_bad).err().unwrap_or_default();
        assert!(
            diags.iter().any(|d| d.code == Some(Code::E0301)),
            "{mount}: expected E0301 for sealed Leak in Portable, got {diags:?}"
        );
    }
}

#[test]
fn detach_and_no_up_state_clauses_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub fn run_noup(f: fn(int) &no(up) -> int) -> int { f(1) }
pub fn run_detach(f: fn() &detach -> int) -> int { f() }
pub fn run_par(a: fn() &up(mut) &detach -> int, b: fn() &up(mut) &detach -> int) -> int { a() + b() }
pub fn send_detached<T>(x: T) &detach(x) -> () { let _ = x }
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/detach_iface.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let iface = Driver.interface(&provider).unwrap();
    let encoded = iface.encode().unwrap();
    let decoded = Interface::decode(&encoded).unwrap();
    assert!(
        decoded.functions["pkg/detach_iface.ril::run_noup"]
            .signature
            .contains("&no(up)"),
        "expected &no(up) in interface: {:?}",
        decoded.functions["pkg/detach_iface.ril::run_noup"].signature
    );
    assert!(
        decoded.functions["pkg/detach_iface.ril::run_detach"]
            .signature
            .contains("&detach"),
        "expected &detach in interface: {:?}",
        decoded.functions["pkg/detach_iface.ril::run_detach"].signature
    );
    assert!(
        decoded.functions["pkg/detach_iface.ril::run_par"]
            .signature
            .contains("&up(mut) &detach"),
        "expected &up(mut) &detach in interface: {:?}",
        decoded.functions["pkg/detach_iface.ril::run_par"].signature
    );
    assert!(
        decoded.functions["pkg/detach_iface.ril::send_detached"]
            .signature
            .contains("&detach(x)"),
        "expected &detach(x) in interface: {:?}",
        decoded.functions["pkg/detach_iface.ril::send_detached"].signature
    );

    // Changing `&detach(x)` on an exported function must be caught by `Interface::compare`.
    let mut revised = VirtualPackage::new(Unit::Lib);
    revised.entry = "pkg/detach_iface.ril".into();
    revised.insert(
        revised.entry.clone(),
        br#"
pub fn run_noup(f: fn(int) &no(up) -> int) -> int { f(1) }
pub fn run_detach(f: fn() &detach -> int) -> int { f() }
pub fn run_par(a: fn() &up(mut) &detach -> int, b: fn() &up(mut) &detach -> int) -> int { a() + b() }
pub fn send_detached<T>(x: T) -> () { let _ = x }
"#
        .to_vec(),
    );
    let rev_iface = Driver.interface(&revised).unwrap();
    let cmp_diags = iface.compare(&rev_iface);
    assert!(
        cmp_diags.iter().any(|d| d.code == Some(Code::E0552)),
        "expected E0552 when removing &detach(x) from published interface, got {cmp_diags:?}"
    );

    for (mount, bytes) in [
        ("library/detach_iface.ril", source.as_slice()),
        ("library/detach_iface.rili", encoded.as_slice()),
    ] {
        // 1. Plain `fn()` cannot satisfy imported `&detach`.
        let mut client1 = VirtualPackage::new(Unit::Lib);
        client1.insert(mount.into(), bytes.to_vec());
        client1.insert(
            client1.entry.clone(),
            br#"
use library/detach_iface
fn bad(f: fn() -> int) -> int { DetachIface::run_detach(f) }
"#
            .to_vec(),
        );
        let d1 = Driver.analyze(&client1).err().unwrap_or_default();
        assert!(
            d1.iter().any(|d| d.code == Some(Code::E0534)),
            "{mount}: expected E0534 for plain fn into &detach, got {d1:?}"
        );

        // 2. Local arena value cannot satisfy imported `&detach(x)`.
        let mut client2 = VirtualPackage::new(Unit::Lib);
        client2.insert(mount.into(), bytes.to_vec());
        client2.insert(
            client2.entry.clone(),
            br#"
use library/detach_iface
use std/sys
fn bad() @io -> !<(), Sys::AllocError> {
    let Ok(mut arena) = Sys::Arena::create(4096) else { Sys::exit_immediate(12) }
    defer Sys::Arena::free(arena)
    Sys::Arena::frame(mut arena, \ref _ -> {
        let local_arr = [1, 2, 3]
        DetachIface::send_detached(local_arr)
        ()
    })
}
"#
            .to_vec(),
        );
        let d2 = Driver.analyze(&client2).err().unwrap_or_default();
        assert!(
            d2.iter().any(|d| d.code == Some(Code::E0608)),
            "{mount}: expected E0608 for local arena into imported &detach(x), got {d2:?}"
        );
    }
}

#[test]
fn with_fn_and_pub_use_eff_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
pub eff Log {
    fn emit(msg: str) -> ()
}
pub use Log::*

pub eff Tick {
    fn step(x: int) @ctl -> int
}

pub type Scope = .{ var count: int }

fn helper(n: int) -> int { n + 10 }

pub with mut fn run_log(mut out: []str) @with(Log) -> () {
    with Log::emit = \m -> { Array::push(mut out, m) }
}

pub with fn run_tick(bias: int) @with(Tick) -> () {
    with @ctl Tick::step = \x, k -> Ctl::resume(k, helper(x) + bias)
}

pub with mut fn open_scope(mut log: []str) -> mut Scope {
    let mut s = Scope.{ var count: 0 }
    defer Array::push(mut log, "closed")
    s
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/with_iface.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let iface = Driver.interface(&provider).unwrap();
    let encoded = iface.encode().unwrap();
    let decoded = Interface::decode(&encoded).unwrap();
    assert!(
        decoded.functions["pkg/with_iface.ril::run_log"]
            .signature
            .contains("@with("),
        "expected @with(...) in interface: {:?}",
        decoded.functions["pkg/with_iface.ril::run_log"].signature
    );

    for (mount, bytes) in [
        ("library/with_iface.ril", source.as_slice()),
        ("library/with_iface.rili", encoded.as_slice()),
    ] {
        // 1. Valid cross-package `with` calls + `pub use Log::*` op call + `mut Scope` return.
        let mut ok_client = VirtualPackage::new(Unit::Lib);
        ok_client.insert(mount.into(), bytes.to_vec());
        ok_client.insert(
            ok_client.entry.clone(),
            br#"
use library/with_iface
fn run() -> int {
    let mut out: []str = []
    with WithIface::run_log(mut out)
    with WithIface::run_tick(5)
    WithIface::emit("hi")
    let v = WithIface::Tick::step(7)
    with WithIface::open_scope(mut out) as mut s
    s.count += v
    s.count
}
"#
            .to_vec(),
        );
        if let Err(diags) = Driver.analyze(&ok_client) {
            panic!("{mount}: valid with_fn client failed: {diags:#?}");
        }

        // 2. Calling imported `pub with fn` outside `with` is rejected with E0624.
        let mut bad_call = VirtualPackage::new(Unit::Lib);
        bad_call.insert(mount.into(), bytes.to_vec());
        bad_call.insert(
            bad_call.entry.clone(),
            br#"
use library/with_iface
fn bad() -> () {
    let mut out: []str = []
    WithIface::run_log(mut out)
}
"#
            .to_vec(),
        );
        let d_call = Driver.analyze(&bad_call).err().unwrap_or_default();
        assert!(
            d_call.iter().any(|d| d.code == Some(Code::E0624)),
            "{mount}: expected E0624 for calling with fn outside with, got {d_call:?}"
        );

        // 3. Escaping `mut Scope` returned by imported `pub with fn` is rejected with E0528.
        let mut bad_escape = VirtualPackage::new(Unit::Lib);
        bad_escape.insert(mount.into(), bytes.to_vec());
        bad_escape.insert(
            bad_escape.entry.clone(),
            br#"
use library/with_iface
fn bad() -> WithIface::Scope {
    let mut out: []str = []
    with WithIface::open_scope(mut out) as mut s
    s
}
"#
            .to_vec(),
        );
        let d_esc = Driver.analyze(&bad_escape).err().unwrap_or_default();
        assert!(
            d_esc.iter().any(|d| d.code == Some(Code::E0528)),
            "{mount}: expected E0528 for escaping mut handle from with fn, got {d_esc:?}"
        );
    }
}

#[test]
fn rili_preserves_writable_inherent_live_and_env() {
    use lang_source::diag::Code;
    let lib_src = br#"
pub type Box = .{ var n: int }
pub type Step = fn() &up -> int
pub type(sub) nom Counter(.{ ^mut next: Step })
pub type(sub) nom Holder<T>(.{ mut items: [^mut]T })
pub type(sub) nom LivePlain(.{ f: Step })
pub type(sub) nom LiveItems<T>(.{ items: [^mut]T })
pub type(sub) nom PlainWrap(.{ x: int, tags: []str })

pub fn make_counter() &env -> new Counter {
    var n = 0
    Counter::(.{ ^mut next: \-> { n += 1; n } })
}

pub mut fn step_counter(mut c: Counter) -> int {
    (c._.next)()
}

pub ^mut fn make_holder<T>(^mut item: T) -> new(^mut item) Holder<T> {
    Holder::(.{ mut items: [^mut item] })
}

pub mut fn bump_holder(mut h: Holder<Box>) -> () {
    if len(ref h._.items) > 0 {
        h._.items[0].n += 1
    }
}

pub fn make_plain() -> PlainWrap {
    PlainWrap::(.{ x: 1, tags: ["ok"] })
}
"#;
    let mut lib = VirtualPackage::new(Unit::Lib);
    lib.entry = "pkg/polish_iface.ril".into();
    lib.insert(lib.entry.clone(), lib_src.to_vec());
    let iface = Driver
        .interface(&lib)
        .expect("polish interface library should compile");
    let encoded = iface.encode().expect("encode .rili");

    for (mount, bytes) in [
        ("library/polish_iface.ril", lib_src.as_slice()),
        ("library/polish_iface.rili", encoded.as_slice()),
    ] {
        // 1. Valid client: Counter & Holder<Box> are writable; PlainWrap is !Writable;
        //    make_counter propagates &env.
        let mut ok_client = VirtualPackage::new(Unit::Lib);
        ok_client.insert(mount.into(), bytes.to_vec());
        ok_client.insert(
            ok_client.entry.clone(),
            br#"
use library/polish_iface

meta let _ = Meta::assert(Meta::is_writable(<PolishIface::Counter>))
meta let _ = Meta::assert(Meta::is_writable(<PolishIface::Holder<PolishIface::Box>>))
meta let _ = Meta::assert(Meta::is_writable(<PolishIface::LivePlain>))
meta let _ = Meta::assert(Meta::is_writable(<PolishIface::LiveItems<PolishIface::Box>>))
meta let _ = Meta::assert(!Meta::is_writable(<PolishIface::PlainWrap>))

pub fn wrap_counter() &env -> new PolishIface::Counter {
    PolishIface::make_counter()
}

pub fn run() -> int {
    let mut c = wrap_counter()
    let a = PolishIface::step_counter(mut c)
    let mut b = PolishIface::Box.{ var n: 1 }
    let mut h = PolishIface::make_holder(^mut b)
    PolishIface::bump_holder(mut h)
    let _p = PolishIface::make_plain()
    a + b.n
}
"#
            .to_vec(),
        );
        if let Err(diags) = Driver.analyze(&ok_client) {
            panic!("{mount}: valid polish client failed: {diags:#?}");
        }

        // 2. Omitting &env when wrapping imported &env factory fails E0510.
        let mut bad_env = VirtualPackage::new(Unit::Lib);
        bad_env.insert(mount.into(), bytes.to_vec());
        bad_env.insert(
            bad_env.entry.clone(),
            br#"
use library/polish_iface
pub fn bad_wrap() -> new PolishIface::Counter {
    PolishIface::make_counter()
}
"#
            .to_vec(),
        );
        let d_env = Driver.analyze(&bad_env).err().unwrap_or_default();
        assert!(
            d_env.iter().any(|d| d.code == Some(Code::E0510)),
            "{mount}: expected E0510 for missing &env across interface, got {d_env:?}"
        );

        // 3. Returning PlainWrap with `-> new` fails E0546 (non-writable across interface).
        let mut bad_new = VirtualPackage::new(Unit::Lib);
        bad_new.insert(mount.into(), bytes.to_vec());
        bad_new.insert(
            bad_new.entry.clone(),
            br#"
use library/polish_iface
pub fn bad_new() -> new PolishIface::PlainWrap {
    PolishIface::make_plain()
}
"#
            .to_vec(),
        );
        let d_new = Driver.analyze(&bad_new).err().unwrap_or_default();
        assert!(
            d_new.iter().any(|d| d.code == Some(Code::E0546)),
            "{mount}: expected E0546 for -> new on non-writable PlainWrap across interface, got {d_new:?}"
        );
    }
}

#[test]
fn explicit_generic_bounds_are_required_canonicalized_and_enforced_across_interfaces() {
    use lang_source::diag::Code;

    // Missing explicit bound on a wrapper signature fails at library definition time (E0301).
    let missing_bound_src = br#"
use std/sys

pub fn pass_atomic<T>(a: ?Sys::Atomic::Atomic<T>) -> ?Sys::Atomic::Atomic<T> {
    a
}
"#;
    let mut lib_missing = VirtualPackage::new(Unit::Lib);
    lib_missing.entry = "pkg/explicit_iface.ril".into();
    lib_missing.insert(lib_missing.entry.clone(), missing_bound_src.to_vec());
    let missing_diags = Driver.interface(&lib_missing).err().unwrap_or_default();
    assert!(
        missing_diags.iter().any(|d| d.code == Some(Code::E0301)),
        "omitting explicit generic bound must fail E0301 at definition: {missing_diags:?}"
    );

    // Guard order canonicalization: `T |> A |> B` and `T |> B |> A` produce identical `.rili`.
    let order_a_src = br#"
use std/sync

pub fn touch_mutex<T |> Meta::Portable |> Meta::Writable>(
    a: ?Sync::Mutex::Mutex<T>,
) -> ?Sync::Mutex::Mutex<T> {
    a
}
"#;
    let order_b_src = br#"
use std/sync

pub fn touch_mutex<T |> Meta::Writable |> Meta::Portable>(
    a: ?Sync::Mutex::Mutex<T>,
) -> ?Sync::Mutex::Mutex<T> {
    a
}
"#;
    let mut lib_a = VirtualPackage::new(Unit::Lib);
    lib_a.entry = "pkg/canon_iface.ril".into();
    lib_a.insert(lib_a.entry.clone(), order_a_src.to_vec());
    let iface_a = Driver
        .interface(&lib_a)
        .expect("order_a library should compile");

    let mut lib_b = VirtualPackage::new(Unit::Lib);
    lib_b.entry = "pkg/canon_iface.ril".into();
    lib_b.insert(lib_b.entry.clone(), order_b_src.to_vec());
    let iface_b = Driver
        .interface(&lib_b)
        .expect("order_b library should compile");

    let compat_diags = iface_a.compare(&iface_b);
    assert!(
        compat_diags.is_empty(),
        "reordering explicit generic guards must stay .rili compatible: {compat_diags:#?}"
    );

    // Explicit bound on `pass_atomic` is enforced across both `.ril` and `.rili`.
    let explicit_src = br#"
use std/sys

pub fn pass_atomic<T |> Sys::Atomic::Target>(a: ?Sys::Atomic::Atomic<T>) -> ?Sys::Atomic::Atomic<T> {
    a
}
"#;
    let mut lib_explicit = VirtualPackage::new(Unit::Lib);
    lib_explicit.entry = "pkg/explicit_iface.ril".into();
    lib_explicit.insert(lib_explicit.entry.clone(), explicit_src.to_vec());
    let iface_explicit = Driver
        .interface(&lib_explicit)
        .expect("explicit bound library should compile");

    let encoded = iface_explicit.encode().expect("encode .rili");
    for (mount, bytes) in [
        ("library/explicit_iface.ril", explicit_src.as_slice()),
        ("library/explicit_iface.rili", encoded.as_slice()),
    ] {
        let mut ok_client = VirtualPackage::new(Unit::Lib);
        ok_client.insert(mount.into(), bytes.to_vec());
        ok_client.insert(
            ok_client.entry.clone(),
            br#"
use std/sys
use library/explicit_iface

pub fn run() -> ?Sys::Atomic::Atomic<I64> {
    ExplicitIface::pass_atomic<I64>(None)
}
"#
            .to_vec(),
        );
        if let Err(diags) = Driver.analyze(&ok_client) {
            panic!("{mount}: valid explicit-bound client failed: {diags:#?}");
        }

        let mut bad_client = VirtualPackage::new(Unit::Lib);
        bad_client.insert(mount.into(), bytes.to_vec());
        bad_client.insert(
            bad_client.entry.clone(),
            br#"
use std/sys
use library/explicit_iface

pub fn run() -> () {
    let _ = ExplicitIface::pass_atomic<str>(None)
}
"#
            .to_vec(),
        );
        let diags = Driver.analyze(&bad_client).err().unwrap_or_default();
        assert!(
            diags.iter().any(|d| d.code == Some(Code::E0301)),
            "{mount}: expected E0301 for violating explicit bound across interface, got {diags:?}"
        );
    }
}

#[test]
fn type_fn_nominal_and_mapped_sum_survive_separate_compilation() {
    use lang_source::diag::Code;

    let source = br#"
use std/meta
use std/template

pub type sum Mode { Fast; Slow(int) }

pub type fn TagOf<S |> Meta::Sum> -> type sum {
    <sum {
        macro(Template::each(Meta::sum_tags(<S>), \tag -> macro {
            macro[Macro::identifier(tag)]
        }))
    }>
}

pub type fn SecretBox<T> -> type(sub) nom { <T> }
pub fn make_box(v: int) -> SecretBox<int> { SecretBox<int>::(v) }
pub fn read_box(b: SecretBox<int>) -> int { b._ }

pub type fn LinearToken<T> -> linear type(sub) sum {
    <sum { Live(T); Dead }>
}
pub fn make_tok(v: int) -> LinearToken<int> { LinearToken<int>::Live(v) }
pub fn drop_tok(t: LinearToken<int>) -> int {
    match t {
        LinearToken<int>::Live(v) -> v
        LinearToken<int>::Dead -> 0
    }
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/type_fn_adt.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let encoded = Driver.interface(&provider).unwrap().encode().unwrap();

    for (mount, bytes) in [
        ("library/type_fn_adt.ril", source.as_slice()),
        ("library/type_fn_adt.rili", encoded.as_slice()),
    ] {
        // 1. Transparent mapped sum + sealed type fn nominal/linear sum work through public API.
        let mut ok_client = VirtualPackage::new(Unit::Lib);
        ok_client.insert(mount.into(), bytes.to_vec());
        ok_client.insert(
            ok_client.entry.clone(),
            br#"
use std/meta
use library/type_fn_adt

type ModeTag = TypeFnAdt::TagOf<TypeFnAdt::Mode>
meta(Meta::assert(Meta::is_flat(<ModeTag>)))

pub fn run() -> int {
    let t = ModeTag::Fast
    let code = match t {
        ModeTag::Fast -> 1
        ModeTag::Slow -> 2
    }
    let b = TypeFnAdt::make_box(10)
    let tok = TypeFnAdt::make_tok(20)
    code + TypeFnAdt::read_box(b) + TypeFnAdt::drop_tok(tok)
}
"#
            .to_vec(),
        );
        if let Err(diags) = Driver.analyze(&ok_client) {
            panic!("{mount}: valid client failed: {diags:#?}");
        }

        // 2. Sealed `type(sub) nom` rejects direct construction outside defining module.
        let mut sealed_nom_bad = VirtualPackage::new(Unit::Lib);
        sealed_nom_bad.insert(mount.into(), bytes.to_vec());
        sealed_nom_bad.insert(
            sealed_nom_bad.entry.clone(),
            br#"
use library/type_fn_adt

pub fn bad() -> TypeFnAdt::SecretBox<int> {
    TypeFnAdt::SecretBox<int>::(1)
}
"#
            .to_vec(),
        );
        let diags = Driver.analyze(&sealed_nom_bad).err().unwrap_or_default();
        assert!(
            diags.iter().any(|d| d.code == Some(Code::E0308)),
            "{mount}: expected E0308 for sealed SecretBox, got {diags:?}"
        );

        // 3. Sealed `linear type(sub) sum` enforces E0625 on unconsumed value.
        let mut linear_bad = VirtualPackage::new(Unit::Lib);
        linear_bad.insert(mount.into(), bytes.to_vec());
        linear_bad.insert(
            linear_bad.entry.clone(),
            br#"
use library/type_fn_adt

pub fn bad() -> () {
    let _ = TypeFnAdt::make_tok(5)
}
"#
            .to_vec(),
        );
        let diags = Driver.analyze(&linear_bad).err().unwrap_or_default();
        assert!(
            diags.iter().any(|d| d.code == Some(Code::E0625)),
            "{mount}: expected E0625 for unconsumed LinearToken, got {diags:?}"
        );
    }
}

#[test]
fn gadt_sum_survives_separate_compilation_and_abi_hash() {
    use lang_source::diag::Code;

    let source = br#"
pub type sum Expr<T> {
    LitInt(int) -> Expr<int>
    LitBool(bool) -> Expr<bool>
    Eq(Expr<int>, Expr<int>) -> Expr<bool>
    If(Expr<bool>, Expr<T>, Expr<T>) -> Expr<T>
}

pub fn eval<T>(e: Expr<T>) -> T {
    match e {
        Expr::LitInt(n) -> n
        Expr::LitBool(b) -> b
        Expr::Eq(a, b) -> eval(a) == eval(b)
        Expr::If(c, t, f) -> if eval(c) { eval(t) } else { eval(f) }
    }
}
"#;
    let mut provider = VirtualPackage::new(Unit::Lib);
    provider.entry = "pkg/gadt_iface.ril".into();
    provider.insert(provider.entry.clone(), source.to_vec());
    let iface = Driver.interface(&provider).unwrap();
    let encoded = iface.encode().unwrap();

    // Changing a GADT variant result index must be detected as a breaking ABI change.
    let mut revised = VirtualPackage::new(Unit::Lib);
    revised.entry = "pkg/gadt_iface.ril".into();
    revised.insert(
        revised.entry.clone(),
        br#"
pub type sum Expr<T> {
    LitInt(int) -> Expr<bool>
    LitBool(bool) -> Expr<bool>
    Eq(Expr<int>, Expr<int>) -> Expr<bool>
    If(Expr<bool>, Expr<T>, Expr<T>) -> Expr<T>
}

pub fn eval<T>(e: Expr<T>) -> T {
    match e {
        Expr::LitInt(_) -> true
        Expr::LitBool(b) -> b
        Expr::Eq(a, b) -> eval(a) == eval(b)
        Expr::If(c, t, f) -> if eval(c) { eval(t) } else { eval(f) }
    }
}
"#
        .to_vec(),
    );
    let rev_iface = Driver.interface(&revised).unwrap();
    let cmp_diags = iface.compare(&rev_iface);
    assert!(
        !cmp_diags.is_empty(),
        "expected Interface::compare to flag GADT variant result index change, got no diagnostics"
    );

    for (mount, bytes) in [
        ("library/gadt_iface.ril", source.as_slice()),
        ("library/gadt_iface.rili", encoded.as_slice()),
    ] {
        let mut ok_client = VirtualPackage::new(Unit::Lib);
        ok_client.insert(mount.into(), bytes.to_vec());
        ok_client.insert(
            ok_client.entry.clone(),
            br#"
use std/meta
use library/gadt_iface

meta(Meta::assert(len(Meta::sum_cases(<GadtIface::Expr<int>>)) == 2))

pub fn eval_int_only(e: GadtIface::Expr<int>) -> int {
    match e {
        GadtIface::Expr::LitInt(n) -> n
        GadtIface::Expr::If(c, t, f) -> if GadtIface::eval(c) {
            eval_int_only(t)
        } else {
            eval_int_only(f)
        }
    }
}

pub fn eval_poly<T>(e: GadtIface::Expr<T>) -> T {
    match e {
        GadtIface::Expr::LitInt(n) -> n + 1
        GadtIface::Expr::LitBool(b) -> !b
        GadtIface::Expr::Eq(a, b) -> eval_poly(a) == eval_poly(b)
        GadtIface::Expr::If(c, t, f) -> if eval_poly(c) {
            eval_poly(t)
        } else {
            eval_poly(f)
        }
    }
}
"#
            .to_vec(),
        );
        if let Err(diags) = Driver.analyze(&ok_client) {
            panic!("{mount}: valid GADT client failed: {diags:#?}");
        }

        let mut bad_client = VirtualPackage::new(Unit::Lib);
        bad_client.insert(mount.into(), bytes.to_vec());
        bad_client.insert(
            bad_client.entry.clone(),
            br#"
use library/gadt_iface

pub fn bad(e: GadtIface::Expr<Nat>) -> GadtIface::Expr<int> { e }
"#
            .to_vec(),
        );
        let diags = Driver.analyze(&bad_client).err().unwrap_or_default();
        assert!(
            diags.iter().any(|d| d.code == Some(Code::E0301)),
            "{mount}: expected E0301 for GADT invariance across interface, got {diags:?}"
        );
    }
}
