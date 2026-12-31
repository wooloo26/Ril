use lang_lint::{LintConfig, LintLevel};

use super::run;

fn findings(src: &str, rule: &str) -> Result<Vec<String>, String> {
    let mut config = LintConfig::default();
    let defaults = run(src, &config)?;
    assert!(defaults.diagnostics.iter().all(|d| d.rule != rule));
    config.insert_manifest_entry(rule, "deny")?;
    let report = run(src, &config)?;
    Ok(report
        .diagnostics
        .iter()
        .filter(|d| d.rule == rule)
        .map(|d| {
            assert_eq!(d.level, LintLevel::Deny);
            assert!(d.fixes.is_empty());
            assert!(!d.help.is_empty());
            src[d.primary.start..d.primary.end].to_owned()
        })
        .collect())
}

#[test]
fn detects_lossy_guards_on_the_same_place_only() -> Result<(), String> {
    let src = r"
pub type nom Counter(.{ value: I64 })
pub meta let LAST: int = 99
pub fn a(x: I64) -> I64 { if in(x, -300..=300) { x } else { 0 } }
pub fn b(x: Counter) -> I64 { if !in(x._.value, 0..24) { -1 } else { x._.value } }
pub fn c(x: I64) -> I64 { if x <= LAST { x } else { 1 } }
pub fn d(x: I64) -> I64 { if 99 < x { 2 } else { x } }
pub fn e(x: I64) -> I64 { if x <= 1 { x } else { 0 } }
pub fn clamp_low(x: I64) -> I64 { if x < 0 { 0 } else { x } }
pub fn clamp_high(x: I64) -> I64 { if 256 > x { x } else { 255 } }
pub fn clamp_lower(x: I64) -> I64 { if x <= -1 { 0 } else { x } }
pub fn unrelated(x: I64, y: I64) -> I64 { if in(x, 0..24) { y } else { 3 } }
pub fn validated(x: I64) -> ?U8 { if in(x, 0..24) { Some(x) } else { None } }
pub fn already_valid(x: U8) -> U8 { if in(x, 0..=255) { x } else { 4 } }
pub fn deliberate(x: I64) -> I64 { if in(x, 0..24) { x } else { let y = 5
    y } }
";
    assert_eq!(
        findings(src, "silent_range_fallback")?,
        ["0", "-1", "1", "2", "0"]
    );
    Ok(())
}

#[test]
fn finds_large_decimal_bounds_in_types_where_clauses_and_guards_only() -> Result<(), String> {
    let src = r"
pub type Word = -2147483648..=2147483647
pub type Size = U62 |> ..=1_000_000
pub meta let LIMIT: int = 250000
pub fn f(x: int) -> bool where x < 100_001 {
    in(x, -100000..=65536) && 4611686018427387903 - x > 65535
}
pub fn valid(x: int) -> bool { x <= LIMIT && in(x, 0..=0xFFFFFF) }
pub fn ordinary() -> int { 1_000_000 }
pub fn tiny(x: int) -> bool { in(x, -65535..=65_535) }
";
    assert_eq!(
        findings(src, "unnamed_large_bound")?,
        [
            "-2147483648",
            "2147483647",
            "1_000_000",
            "100_001",
            "-100000",
            "65536",
            "4611686018427387903",
        ]
    );
    let mut cfg = LintConfig::default();
    cfg.insert_manifest_entry("unnamed_large_bound", "warn")?;
    let report = run(src, &cfg)?;
    for named in ["I32_MIN", "I32_MAX", "U62_MAX"] {
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.help.iter().any(|h| h.contains(named)))
        );
    }
    Ok(())
}

#[test]
fn suppressing_an_input_policy_requires_a_reason_even_for_expect() -> Result<(), String> {
    let src = r"
-- lint: allow(silent_range_fallback)
pub fn a(x: int) -> int { if in(x, 0..=99) { x } else { 0 } }
-- lint: expect(unnamed_large_bound)
pub type B = 0..=200000
-- lint: expect(silent_range_fallback) -- zero denotes an absent sample in this protocol
pub fn c(x: int) -> int { if in(x, 1..=99) { x } else { 0 } }
";
    let mut cfg = LintConfig::default();
    for rule in ["silent_range_fallback", "unnamed_large_bound"] {
        cfg.insert_manifest_entry(rule, "deny")?;
    }
    let report = run(src, &cfg)?;
    let count = |rule| report.diagnostics.iter().filter(|d| d.rule == rule).count();
    assert_eq!(count("malformed_lint_directive"), 2, "{report:?}");
    assert_eq!(count("silent_range_fallback"), 1, "{report:?}");
    assert_eq!(count("unnamed_large_bound"), 1, "{report:?}");
    assert_eq!(count("unfulfilled_expect"), 0, "{report:?}");
    Ok(())
}

#[test]
fn a_helper_guard_on_live_state_is_not_a_safe_constant_fold() -> Result<(), String> {
    let src = r"
pub fn run() -> int {
    let mut st = .{ var n: 0 }
    loop @diverge {
        if st.n > 0 { return read() }
        st.n = 1
        recur()
    }
where
    ref fn read() &up(ref st) -> int {
        if st.n == 0 { return 0 }
        1
    }
}
";
    let report = run(src, &LintConfig::default())?;
    assert!(
        report.diagnostics.iter().all(|d| !matches!(
            d.rule.as_str(),
            "redundant_bounds_check" | "unreachable_code"
        )),
        "{report:?}"
    );
    Ok(())
}
