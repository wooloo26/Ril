use std::path::Path;

use lang_access::{
    Access,
    iface::{FORMAT_VERSION, Interface},
};
use lang_driver::Driver;
use lang_test::parse_suite;

#[test]
fn interface_roundtrip_is_stable_and_detects_corruption() {
    let suite = parse_suite(
        Path::new("via.ril"),
        include_str!("../../../../../tests/via.ril"),
    )
    .unwrap();
    let baseline = suite
        .cases
        .iter()
        .find(|case| case.id == "changing_published_result_array_length_breaks_compatibility")
        .and_then(|case| case.baseline.as_ref())
        .unwrap();
    let interface = Driver.interface(baseline).unwrap();
    let encoded = interface.encode().unwrap();
    let readback = Interface::decode(&encoded).unwrap();
    assert_eq!(encoded, readback.encode().unwrap());
    let mut corrupt_bin = encoded.clone();
    if let Some(last) = corrupt_bin.last_mut() {
        *last ^= 0xff;
    }
    assert!(Interface::decode(&corrupt_bin).is_err());

    let text = String::from_utf8(interface.encode_json().unwrap()).unwrap();
    let other_version = text.replace(
        &format!("\"format_version\": {FORMAT_VERSION}"),
        "\"format_version\": 0",
    );
    assert!(Interface::decode(other_version.as_bytes()).is_err());
    let corrupted = text.replace("\"array_len\": 2", "\"array_len\": 3");
    assert_ne!(text, corrupted);
    assert!(Interface::decode(corrupted.as_bytes()).is_err());
}

#[test]
fn forwarded_via_identity_publishes_new_guarantee_only_for_new_input() {
    use lang_access::Input;

    let suite = parse_suite(
        Path::new("via.ril"),
        include_str!("../../../../../tests/via.ril"),
    )
    .unwrap();
    let case = suite
        .cases
        .iter()
        .find(|case| case.id == "replacing_inline_via_body_with_forwarding_is_compatible")
        .unwrap();
    let interface = Driver.interface(&case.pkg).unwrap();
    let decoded = Interface::decode(&interface.encode().unwrap()).unwrap();
    assert_eq!(decoded.functions.len(), 1);
    let relay = decoded.functions.values().next().unwrap();
    for input in [Input::Plain, Input::Ref, Input::New] {
        assert!(relay.domain.iter().any(|row| row.modes == [input]));
    }
    for row in &relay.domain {
        assert_eq!(row.summary.constructs, row.modes == [Input::New]);
    }
}

#[test]
fn composite_via_rows_publish_the_attenuated_member_source() {
    use lang_access::{Coordinate, Input, ReturnSource};

    let suite = parse_suite(
        Path::new("via.ril"),
        include_str!("../../../../../tests/via.ril"),
    )
    .unwrap();
    let case = suite
        .cases
        .iter()
        .find(|case| case.id == "record_member_via_can_be_bound_and_forwarded")
        .unwrap();
    let interface = Driver.interface(&case.pkg).unwrap();
    let decoded = Interface::decode(&interface.encode().unwrap()).unwrap();
    let export = decoded.functions.values().next().unwrap();
    assert_eq!(export.domain.len(), 4);
    for (mode, access) in [
        (Input::Plain, Access::Immutable),
        (Input::Ref, Access::Ref),
        (Input::Mut, Access::Ref),
        (Input::Shared, Access::Ref),
    ] {
        let row = export
            .domain
            .iter()
            .find(|row| row.modes == [mode])
            .unwrap();
        assert!(!row.summary.constructs);
        assert_eq!(
            row.summary.return_sources,
            [ReturnSource {
                formal: 0,
                source_path: vec![Coordinate::Field("child".into())],
                result_path: Vec::new(),
                access,
            }]
        );
    }
}

#[test]
fn published_storage_updates_keep_the_destination_and_written_source() {
    use lang_access::{Coordinate, ReturnSource};

    let suite = parse_suite(
        Path::new("via.ril"),
        include_str!("../../../../../tests/via.ril"),
    )
    .unwrap();
    let case = suite
        .cases
        .iter()
        .find(|case| case.id == "a_helper_can_keep_the_same_published_storage_contract")
        .unwrap();
    let interface = Driver.interface(&case.pkg).unwrap();
    let decoded = Interface::decode(&interface.encode().unwrap()).unwrap();
    let export = decoded.functions.values().next().unwrap();
    let [update] = export.summary.storage_updates.as_slice() else {
        panic!("missing forwarded storage update");
    };
    assert!(update.definite);
    assert_eq!(update.formal, 0);
    assert_eq!(update.path, [Coordinate::Field("item".into())]);
    assert_eq!(
        update.sources,
        [ReturnSource {
            formal: 1,
            source_path: Vec::new(),
            result_path: Vec::new(),
            access: Access::Shared,
        }]
    );
}

#[test]
fn higher_order_via_rows_publish_callback_reception() {
    use lang_access::{Input, Invocation, InvocationMode};

    let suite = parse_suite(
        Path::new("via.ril"),
        include_str!("../../../../../tests/via.ril"),
    )
    .unwrap();
    let case = suite
        .cases
        .iter()
        .find(|case| case.id == "forwarding_preserves_higher_order_mode_requirements")
        .unwrap();
    let interface = Driver.interface(&case.pkg).unwrap();
    let decoded = Interface::decode(&interface.encode().unwrap()).unwrap();
    let export = decoded.functions.values().next().unwrap();
    let invocation = |mode| Invocation {
        receiver: 0,
        parameter: 0,
        mode,
        preserves_input: false,
    };
    assert_eq!(
        export.summary.invocations,
        [invocation(InvocationMode::Formal(1))]
    );
    assert_eq!(export.domain.len(), 25);
    for row in &export.domain {
        let [_, input]: [Input; 2] = row.modes.as_slice().try_into().unwrap();
        assert_eq!(
            row.summary.invocations,
            [invocation(InvocationMode::Input(input))]
        );
    }
}

#[test]
fn exported_callback_results_retain_their_call_entry_sources() {
    use lang_access::{Input, InvocationMode, ReturnSource};

    let suite = parse_suite(
        Path::new("via.ril"),
        include_str!("../../../../../tests/via.ril"),
    )
    .unwrap();
    let case = suite
        .cases
        .iter()
        .find(|case| case.id == "forwarding_preserves_callback_result_sources")
        .unwrap();
    let interface = Driver.interface(&case.pkg).unwrap();
    let decoded = Interface::decode(&interface.encode().unwrap()).unwrap();
    let export = decoded.functions.values().next().unwrap();
    let [result] = export.summary.callback_returns.as_slice() else {
        panic!("missing callback return");
    };
    assert_eq!(result.receiver, 0);
    assert!(result.result_path.is_empty());
    let [argument] = result.arguments.as_slice() else {
        panic!("missing forwarded argument");
    };
    assert_eq!(argument.modes, [InvocationMode::Formal(1)]);
    assert_eq!(
        argument
            .sources
            .iter()
            .map(|source| source.formal)
            .collect::<Vec<_>>(),
        [1]
    );
    let row = export
        .domain
        .iter()
        .find(|row| row.modes == [Input::Plain, Input::Ref])
        .unwrap();
    let [result] = row.summary.callback_returns.as_slice() else {
        panic!("missing specialized return");
    };
    let [argument] = result.arguments.as_slice() else {
        panic!("missing specialized argument");
    };
    assert_eq!(argument.modes, [InvocationMode::Input(Input::Ref)]);
    assert_eq!(
        argument.sources,
        [ReturnSource {
            formal: 1,
            source_path: Vec::new(),
            result_path: Vec::new(),
            access: Access::Ref,
        }]
    );
}
