use std::{
    collections::BTreeSet,
    ffi::OsStr,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

use lang_access::{Access, horn, iface::Interface};
use lang_driver::Driver;
use lang_test::{CaseMode, Stage, TestDriver, parse_suite, run_worker};

#[allow(clippy::expect_used)]
pub(crate) fn require_horn_oracle() -> std::ffi::OsString {
    std::env::var_os("HORN_ORACLE")
        .expect("HORN_ORACLE must be set when running Lean oracle tests (use `just formal-verify`)")
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn storage_contracts_agree_with_lean() {
    use lang_access::Coordinate;

    let oracle = require_horn_oracle();
    let suite = parse_suite(
        Path::new("via.ril"),
        include_str!("../../../../../tests/via.ril"),
    )
    .unwrap();
    let output = query(&oracle, "recursive-storage", b"[]").unwrap();
    let contracts = serde_json::from_slice::<Vec<(String, (bool, Vec<usize>))>>(&output).unwrap();
    assert_eq!(contracts.len(), 5);
    for (case_id, (definite, formals)) in contracts {
        let case = suite.cases.iter().find(|case| case.id == case_id).unwrap();
        let interface = Driver.interface(&case.pkg).unwrap();
        let decoded = Interface::decode(&interface.encode().unwrap()).unwrap();
        assert_eq!(decoded.functions.len(), 1, "{case_id}");
        let export = decoded.functions.values().next().unwrap();
        let update = export
            .summary
            .storage_updates
            .iter()
            .find(|update| update.formal == 0 && update.path == [Coordinate::Field("item".into())])
            .unwrap();
        assert_eq!(update.definite, definite, "{case_id}");
        assert!(!update.constructs, "{case_id}");
        assert!(update.callback_returns.is_empty(), "{case_id}");
        assert_eq!(update.sources.len(), formals.len(), "{case_id}");
        for (source, formal) in update.sources.iter().zip(formals) {
            assert_eq!(source.formal, formal, "{case_id}");
            assert_eq!(source.access, Access::Shared, "{case_id}");
            assert!(source.source_path.is_empty(), "{case_id}");
            assert!(source.result_path.is_empty(), "{case_id}");
        }
    }
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn exported_horn_facts_agree_with_lean() {
    let oracle = require_horn_oracle();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let mut work = Vec::new();
    for suite in lang_test::discover(&root).unwrap() {
        for case in suite.cases {
            if let Some(baseline) = case.baseline {
                work.push((format!("{}::{} (baseline)", suite.name, case.id), baseline));
                work.push((format!("{}::{} (revision)", suite.name, case.id), case.pkg));
            } else {
                work.push((format!("{}::{} (source)", suite.name, case.id), case.pkg));
            }
        }
    }
    let workers = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(4)
        .min(work.len().max(1));
    let chunk_size = work.len().div_ceil(workers);
    let cases: Vec<_> = std::thread::scope(|scope| {
        let handles: Vec<_> = work
            .chunks(chunk_size)
            .map(|chunk| {
                scope.spawn(move || {
                    chunk
                        .iter()
                        .filter_map(|(label, package)| {
                            Driver
                                .horn_rules(package)
                                .ok()
                                .map(|rules| (label.clone(), rules))
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| handle.join().unwrap())
            .collect()
    });
    assert!(cases.len() >= 75);
    let requests = cases.iter().map(|(_, rules)| rules).collect::<Vec<_>>();
    let mut child = Command::new(oracle)
        .arg("batch")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let input = serde_json::to_vec(&requests).unwrap();
    child.stdin.take().unwrap().write_all(&input).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let expected: Vec<BTreeSet<usize>> = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(cases.len(), expected.len());
    for ((case, rules), expected) in cases.into_iter().zip(expected) {
        assert_eq!(horn::solve(&rules), expected, "{case}");
    }
}

pub(crate) fn access_number(access: Access) -> u8 {
    match access {
        Access::Immutable => 0,
        Access::Ref => 1,
        Access::Mut => 2,
        Access::Shared => 3,
    }
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn path_attenuation_agrees_with_lean() {
    let oracle = require_horn_oracle();
    const MODES: [Access; 4] = [Access::Immutable, Access::Ref, Access::Mut, Access::Shared];
    let mut paths = Vec::new();
    let mut depth = vec![Vec::new()];
    for _ in 0..4 {
        depth = depth
            .into_iter()
            .flat_map(|prefix| {
                MODES.map(|mode| {
                    let mut path = prefix.clone();
                    path.push(mode);
                    path
                })
            })
            .collect();
        paths.extend(depth.iter().cloned());
    }
    let input: Vec<_> = paths
        .iter()
        .map(|path| path.iter().copied().map(access_number).collect::<Vec<_>>())
        .collect();
    let expected: Vec<_> = paths
        .iter()
        .map(|path| {
            let (&root, members) = path.split_first().unwrap();
            access_number(members.iter().copied().fold(root, Access::project))
        })
        .collect();
    let mut child = Command::new(oracle)
        .arg("path-access")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(&serde_json::to_vec(&input).unwrap())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    assert_eq!(
        serde_json::from_slice::<Vec<u8>>(&output.stdout).unwrap(),
        expected
    );
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn call_entry_examples_agree_with_lean() {
    let oracle = require_horn_oracle();
    let suite = parse_suite(
        Path::new("access.ril"),
        include_str!("../../../../../tests/access.ril"),
    )
    .unwrap();
    let output = query(&oracle, "call-entry", b"[]").unwrap();
    let results: Vec<(String, bool)> = serde_json::from_slice(&output).unwrap();
    assert_eq!(results.len(), 4);
    for (name, accepted) in results {
        let case = suite.cases.iter().find(|case| case.id == name).unwrap();
        let diagnostics = Driver.check_stage(&case.pkg, Stage::Access).diagnostics;
        assert_eq!(diagnostics.is_empty(), accepted, "{name}: {diagnostics:?}");
    }
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn ctl_linearity_examples_agree_with_lean() {
    let oracle = require_horn_oracle();
    let compile = parse_suite(
        Path::new("isolation.ril"),
        include_str!("../../../../../tests/concurrency_isolation.ril"),
    )
    .unwrap();
    let runtime = parse_suite(
        Path::new("fifo.ril"),
        include_str!("../../../../../tests/concurrency_fifo.ril"),
    )
    .unwrap();
    let output = query(&oracle, "ctl-linearity", b"[]").unwrap();
    let results: Vec<(String, bool)> = serde_json::from_slice(&output).unwrap();
    assert_eq!(results.len(), 9);
    let temporary = tempfile::tempdir().unwrap();
    for (name, accepted) in results {
        let case = compile
            .cases
            .iter()
            .chain(&runtime.cases)
            .find(|case| case.id == name)
            .unwrap();
        if matches!(case.mode, CaseMode::RunPass) {
            let executable = temporary.path().join(&name);
            Driver.build_aot(&case.pkg, &executable).unwrap();
            let execution = run_worker(&mut Command::new(executable)).unwrap();
            assert_eq!(
                execution.status.success(),
                accepted,
                "{name}: {:?}",
                String::from_utf8_lossy(&execution.stderr)
            );
        } else {
            let diagnostics = Driver.check_stage(&case.pkg, Stage::Access).diagnostics;
            assert_eq!(diagnostics.is_empty(), accepted, "{name}: {diagnostics:?}");
        }
    }
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn draft_path_updates_agree_with_lean() {
    let oracle = require_horn_oracle();
    let runtime = parse_suite(
        Path::new("effects.ril"),
        include_str!("../../../../../tests/runtime_effects.ril"),
    )
    .unwrap();
    let output = query(&oracle, "draft", b"[]").unwrap();
    let results: Vec<(String, Option<Vec<u64>>)> = serde_json::from_slice(&output).unwrap();
    assert_eq!(results.len(), 6);
    let temporary = tempfile::tempdir().unwrap();
    for (name, observation) in results {
        let values = observation.unwrap_or_else(|| panic!("{name}: Lean produced no observation"));
        let expected = format!(
            "{}\n",
            values
                .iter()
                .map(u64::to_string)
                .collect::<Vec<_>>()
                .join(":")
        );
        let case = runtime.cases.iter().find(|case| case.id == name).unwrap();
        let executable = temporary.path().join(&name);
        Driver.build_aot(&case.pkg, &executable).unwrap();
        // Each source case also checks identical AOT and JIT results in the
        // main suite, whose executable serves as the JIT worker.
        let output = run_worker(&mut Command::new(executable)).unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        if let CaseMode::RunPanic(Some(message)) = &case.mode {
            assert_eq!(output.status.code(), Some(1), "{name}: {stderr}");
            assert!(
                stderr.lines().any(|line| {
                    line.strip_prefix("[RT_PANIC]").map(str::trim) == Some(message)
                }),
                "{name}: {stderr}"
            );
        } else {
            assert!(output.status.success(), "{name}: {stderr}");
        }
        assert_eq!(output.stdout, expected.as_bytes(), "{name}");
    }
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn draft_root_and_constructor_checks_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("draft-roots", 9)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn access_ledger_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("access-ledger", 45)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn visibility_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("visibility", 8)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn boundary_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("boundary", 7)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn call_authority_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("call-authority", 40)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn published_call_obligations_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    let oracle = require_horn_oracle();
    let suite = parse_suite(
        Path::new("access.ril"),
        include_str!("../../../../../tests/access.ril"),
    )?;
    let output = query(&oracle, "call-obligations", b"[]")?;
    type Obligations = (Vec<usize>, Vec<usize>);
    let expected: Vec<(String, Obligations)> = serde_json::from_slice(&output)?;
    assert_eq!(expected.len(), 4);
    for (case_id, (writes, retained)) in expected {
        let case = suite.cases.iter().find(|case| case.id == case_id).unwrap();
        let interface = Driver.interface(&case.pkg).unwrap();
        let decoded = Interface::decode(&interface.encode()?)?;
        assert_eq!(decoded.functions.len(), 1, "{case_id}");
        let summary = &decoded.functions.values().next().unwrap().summary;
        assert_eq!(summary.writes, writes, "{case_id}");
        let returned: BTreeSet<_> = summary
            .return_sources
            .iter()
            .filter(|source| source.access == Access::Shared)
            .map(|source| source.formal)
            .collect();
        let retained: BTreeSet<_> = retained.into_iter().collect();
        assert_eq!(returned, retained, "{case_id}: returned writers");
        let all_retained: BTreeSet<_> = returned
            .into_iter()
            .chain(summary.retained.iter().copied())
            .collect();
        assert_eq!(all_retained, retained, "{case_id}: retained writers");
    }
    Ok(())
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn provenance_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("provenance", 30)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn graph_authority_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("graph", 26)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn cleanup_composition_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("cleanup-composition", 3)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn scoped_resource_examples_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("scoped", 12)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn summary_signatures_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("summary-signatures", 47)
}

#[test]
#[ignore = "requires HORN_ORACLE; run via `just formal-verify`"]
fn result_patterns_agree_with_lean() -> Result<(), Box<dyn std::error::Error>> {
    check_access_examples("result-patterns", 62)
}

fn check_access_examples(operation: &str, count: usize) -> Result<(), Box<dyn std::error::Error>> {
    let oracle = require_horn_oracle();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../tests");
    let suites = lang_test::discover(&root)?;
    let output = query(&oracle, operation, b"[]")?;
    let results: Vec<(String, bool)> = serde_json::from_slice(&output)?;
    assert_eq!(results.len(), count);
    for (name, accepted) in results {
        let case = suites
            .iter()
            .flat_map(|suite| &suite.cases)
            .find(|case| case.id == name)
            .ok_or_else(|| format!("no Ril case named {name} for Lean operation {operation}"))?;
        let diagnostics = match &case.baseline {
            Some(baseline) => Driver.check_compat(baseline, &case.pkg).diagnostics,
            None => Driver.check_stage(&case.pkg, Stage::Access).diagnostics,
        };
        assert_eq!(diagnostics.is_empty(), accepted, "{name}: {diagnostics:?}");
        if let CaseMode::CompileFail(code) | CaseMode::CompatFail(code) = case.mode {
            assert!(
                diagnostics.iter().any(|diag| diag.code == Some(code)),
                "{name}: {diagnostics:?}"
            );
        }
    }
    Ok(())
}

pub(crate) fn query(
    oracle: &OsStr,
    operation: &str,
    input: &[u8],
) -> Result<Vec<u8>, Box<dyn std::error::Error>> {
    let mut child = Command::new(oracle)
        .arg(operation)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("missing oracle input pipe")?
        .write_all(input)?;
    let output = child.wait_with_output()?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(format!("Lean oracle failed for {operation}").into())
    }
}
