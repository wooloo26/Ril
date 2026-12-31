//! Static registry of all Ril lint rules.

use lang_source::fix::{DiagnosticTag, FixSafety};

use crate::config::{LintCategory, LintLevel};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum LintStage {
    Syntax,
    Hir,
    Typed,
    Access,
}

#[derive(Clone, Copy, Debug)]
pub struct LintDescriptor {
    pub id: &'static str,
    pub category: LintCategory,
    pub default_level: LintLevel,
    pub stage: LintStage,
    pub summary: &'static str,
    pub fix_safety: Option<FixSafety>,
    pub tags: &'static [DiagnosticTag],
    pub is_pedantic: bool,
}

impl LintDescriptor {
    /// Both `allow` and `expect` require a trailing explanation for these rules.
    pub const fn requires_suppression_reason(&self) -> bool {
        matches!(
            self.id.as_bytes(),
            b"may_abort"
                | b"may_diverge"
                | b"unverified_ffi_contract"
                | b"explicit_panic"
                | b"silent_range_fallback"
                | b"unnamed_large_bound"
                | b"unhandled_panic_in_main"
                | b"explicit_forbid_implicit_behavior"
                | b"explicit_forbid_alloc_gc"
                | b"accidental_stackful_ctl"
        )
    }
}

const NO_TAGS: &[DiagnosticTag] = &[];
const UNNECESSARY: &[DiagnosticTag] = &[DiagnosticTag::Unnecessary];

// Directive meta-lints (4)
pub const CANNOT_SUPPRESS_ERROR: LintDescriptor = LintDescriptor {
    id: "cannot_suppress_error",
    category: LintCategory::Correctness,
    default_level: LintLevel::Deny,
    stage: LintStage::Syntax,
    summary: "Spec-normative compiler errors (E0xxx) cannot be suppressed by lint directives",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNKNOWN_LINT_RULE: LintDescriptor = LintDescriptor {
    id: "unknown_lint_rule",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Lint directive references an unknown rule or category",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNFULFILLED_EXPECT: LintDescriptor = LintDescriptor {
    id: "unfulfilled_expect",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "`-- lint: expect(...)` directive matched zero findings in its scope",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNUSED_LINT_ALLOW: LintDescriptor = LintDescriptor {
    id: "unused_lint_allow",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "`-- lint: allow(...)` directive did not suppress any active lint finding",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const MALFORMED_LINT_DIRECTIVE: LintDescriptor = LintDescriptor {
    id: "malformed_lint_directive",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Syntax or placement error in `-- lint:` / `--! lint:` directive",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};

// Correctness (9)
pub const SELF_COMPARISON: LintDescriptor = LintDescriptor {
    id: "self_comparison",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Comparing a side-effect-free expression to itself (exempting `f64` NaN checks)",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SELF_ASSIGNMENT: LintDescriptor = LintDescriptor {
    id: "self_assignment",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Assigning a place directly to itself",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const IDENTICAL_BRANCHES: LintDescriptor = LintDescriptor {
    id: "identical_branches",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`if` / `else` branches or `match` arms have identical bodies",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const ERASING_OP: LintDescriptor = LintDescriptor {
    id: "erasing_op",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Pure integer operation that always evaluates to zero (`x * 0`, `x & 0`, `x ^ x`, `x - x`)",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SUSPICIOUS_EMPTY_DEFER: LintDescriptor = LintDescriptor {
    id: "suspicious_empty_defer",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Empty `defer {}` or `defer ()` cleanup does nothing",
    fix_safety: Some(FixSafety::Unsafe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNUSED_EFFECT_HANDLER: LintDescriptor = LintDescriptor {
    id: "unused_effect_handler",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "`with` effect handler is never exercised in its governed scope",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_WITH_SHADOW: LintDescriptor = LintDescriptor {
    id: "redundant_with_shadow",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "`with` handler is immediately shadowed by another handler for the same operation",
    fix_safety: Some(FixSafety::Unsafe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const UNUSED_PURE_EXPR: LintDescriptor = LintDescriptor {
    id: "unused_pure_expr",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "Pure non-unit expression statement value is discarded",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const IGNORED_OPTION_RESULT: LintDescriptor = LintDescriptor {
    id: "ignored_option_result",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Optional `?T` expression statement discarded without `let _ = ...`",
    fix_safety: Some(FixSafety::Unsafe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNVERIFIED_FFI_CONTRACT: LintDescriptor = LintDescriptor {
    id: "unverified_ffi_contract",
    category: LintCategory::Correctness,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Foreign declaration assumes the host cannot abort or diverge",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SILENT_RANGE_FALLBACK: LintDescriptor = LintDescriptor {
    id: "silent_range_fallback",
    category: LintCategory::Correctness,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "A range check silently substitutes an integer literal for the checked value",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNNAMED_LARGE_BOUND: LintDescriptor = LintDescriptor {
    id: "unnamed_large_bound",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "A range or comparison uses an unnamed decimal bound larger in magnitude than U16_MAX",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MAY_ABORT: LintDescriptor = LintDescriptor {
    id: "may_abort",
    category: LintCategory::Correctness,
    default_level: LintLevel::Deny,
    stage: LintStage::Access,
    summary: "Operation or recursion may trigger an unrecoverable process abort (`@abort`)",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MAY_DIVERGE: LintDescriptor = LintDescriptor {
    id: "may_diverge",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "Loop, recursion, or indirect call is not statically proved terminating (`@diverge`)",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNHANDLED_PANIC_IN_MAIN: LintDescriptor = LintDescriptor {
    id: "unhandled_panic_in_main",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "Executable `main` function has an unhandled implicit `@panic` path",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};

// Unused (7)
pub const UNUSED_IMPORT: LintDescriptor = LintDescriptor {
    id: "unused_import",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Imported module or symbol is never referenced",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const UNUSED_BINDING: LintDescriptor = LintDescriptor {
    id: "unused_binding",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Plain local binding is never read (prefix with `_` if intentional)",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const UNUSED_PARAM: LintDescriptor = LintDescriptor {
    id: "unused_param",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Function parameter is never referenced (prefix with `_` if intentional)",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const UNUSED_PRIVATE_ITEM: LintDescriptor = LintDescriptor {
    id: "unused_private_item",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Private declaration is never referenced",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const UNREACHABLE_PUB: LintDescriptor = LintDescriptor {
    id: "unreachable_pub",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "`pub` item inside a private `sub` cannot be reached outside the module",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const UNREACHABLE_CODE: LintDescriptor = LintDescriptor {
    id: "unreachable_code",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Statement or branch can never execute",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const UNUSED_GENERIC_PARAM: LintDescriptor = LintDescriptor {
    id: "unused_generic_param",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Generic parameter on function or type alias is never used",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};

// Idiom (13)
pub const REDUNDANT_CLONE: LintDescriptor = LintDescriptor {
    id: "redundant_clone",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "`clone(...)` on an already deeply immutable snapshot received as immutable",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const NOOP_DERIVE: LintDescriptor = LintDescriptor {
    id: "noop_derive",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "`derive` block performs no writes on its draft",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_ACCESSOR_SHORTHAND: LintDescriptor = LintDescriptor {
    id: "prefer_accessor_shorthand",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Simple projection closure `\\x -> x.field` can use `\\.field` shorthand",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_SHORTHAND_RECORD: LintDescriptor = LintDescriptor {
    id: "prefer_shorthand_record",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Record field `.{ x: x }` can use shorthand `.{ x }`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MANUAL_QUESTION_MARK: LintDescriptor = LintDescriptor {
    id: "manual_question_mark",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Trivial `match` propagating `Err`/`None` can use `?`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MANUAL_FALLBACK: LintDescriptor = LintDescriptor {
    id: "manual_fallback",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Trivial `match` providing fallback for `None` can use `??` (or `Result::to_option(r) ?? fb` for `Result`)",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MANUAL_SAFE_NAV: LintDescriptor = LintDescriptor {
    id: "manual_safe_nav",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`match opt { Some(v) -> Some(v.f); None -> None }` can use `opt?.f`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_LET_ELSE: LintDescriptor = LintDescriptor {
    id: "prefer_let_else",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`if let P = e { ... } else { diverge }` or `let x = match e { P -> v; _ -> diverge }` can use `let ... else`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_LET_DISCARD: LintDescriptor = LintDescriptor {
    id: "redundant_let_discard",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`let _ = expr` on `()` or `meta let _ = expr` on `()`/`never` (write `expr` or `meta expr` directly)",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_BOOL_BRANCH: LintDescriptor = LintDescriptor {
    id: "redundant_bool_branch",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Redundant boolean literal branch or comparison (`if c { true } else { false }`, `x == true`)",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MATCH_ON_BOOL: LintDescriptor = LintDescriptor {
    id: "match_on_bool",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`match` on `bool` can be written more clearly as `if / else`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SINGLE_ARM_MATCH: LintDescriptor = LintDescriptor {
    id: "single_arm_match",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Single-action `match` on `?T` can use `if let`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const COLLAPSIBLE_IF: LintDescriptor = LintDescriptor {
    id: "collapsible_if",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Nested `if a { if b { ... } }` can be combined with `&&`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const NEEDLESS_RETURN: LintDescriptor = LintDescriptor {
    id: "needless_return",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Explicit `return` on the final tail expression of a function",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_LEAVE: LintDescriptor = LintDescriptor {
    id: "redundant_leave",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Explicit `leave <expr>` on the final tail expression of a value-exiting `loop`",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_ONWARD: LintDescriptor = LintDescriptor {
    id: "redundant_onward",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Explicit `onward` / `onward <expr>` on the final tail expression of a `per` loop",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_TRAILING_PARENS: LintDescriptor = LintDescriptor {
    id: "redundant_trailing_parens",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Empty `()` immediately before a trailing closure (`f() \\x -> ...` → `f \\x -> ...`)",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_CLOSURE: LintDescriptor = LintDescriptor {
    id: "redundant_closure",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Closure `\\x -> f(x)` can be replaced directly with `f`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const NEEDLESS_NOMINAL_ROUNDTRIP: LintDescriptor = LintDescriptor {
    id: "needless_nominal_roundtrip",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Immediate wrap/unwrap round-trip (`T::(x)._` or `T::(w._)`)",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const NESTED_ANGLE_GENERIC_ARG: LintDescriptor = LintDescriptor {
    id: "nested_angle_generic_arg",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Nested `<...>` inside generic argument list obscures whether a type or `type<T>` value is passed",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_OPEN_BOTH: LintDescriptor = LintDescriptor {
    id: "prefer_open_both",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Both `@..` and `&..` are present; combine them into canonical `@&`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_CHECKED_ACCESS: LintDescriptor = LintDescriptor {
    id: "redundant_checked_access",
    category: LintCategory::Idiom,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Checked `?[i]`/`?[k]` (or `?[i]?`) where Ril's DBM prover already proves bounds/membership",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const EXPLICIT_PANIC: LintDescriptor = LintDescriptor {
    id: "explicit_panic",
    category: LintCategory::Correctness,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Runtime reference to the panic primitive or panicking test helpers outside tests",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PANIC_IN_FALLIBLE_FN: LintDescriptor = LintDescriptor {
    id: "panic_in_fallible_fn",
    category: LintCategory::Idiom,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Explicit `panic(...)` inside a function returning fallible `!<T, E>`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};

// Style
pub const IMPORT_ORDER: LintDescriptor = LintDescriptor {
    id: "import_order",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Top-level `use` imports are not canonically grouped (`std/` → deps → `pkg/`) and sorted",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const DUPLICATE_IMPORT_MODULE: LintDescriptor = LintDescriptor {
    id: "duplicate_import_module",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Multiple `use` statements import from the same module in the same scope",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_IMPORT_ALIAS: LintDescriptor = LintDescriptor {
    id: "redundant_import_alias",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Import alias matches the default imported name",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_TYPE_QUALIFICATION: LintDescriptor = LintDescriptor {
    id: "redundant_type_qualification",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "A shorter type path already denotes the same definition",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_MODULE_TYPE_IMPORT: LintDescriptor = LintDescriptor {
    id: "redundant_module_type_import",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "The module import already binds this public type",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_PRELUDE_IMPORT: LintDescriptor = LintDescriptor {
    id: "redundant_prelude_import",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Bare `use std/<m>` or `use std/{set::Set,ctl::Ctl}` is redundant because `std/prelude` already re-exports it",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_VARIANT_PARENS: LintDescriptor = LintDescriptor {
    id: "redundant_variant_parens",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Redundant inner parentheses in `V(())` or `V((a, b))`; write `V()` or `V(a, b)` directly",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_WILDCARDS: LintDescriptor = LintDescriptor {
    id: "redundant_wildcards",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Consecutive `_` wildcards or `_` adjacent to `..` in positional patterns can be collapsed to `..`",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_PARENS: LintDescriptor = LintDescriptor {
    id: "redundant_parens",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Unnecessary parentheses around condition, return value, recur initializer, defer body, or single atom",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SHADOWED_LIVE_BINDING: LintDescriptor = LintDescriptor {
    id: "shadowed_live_binding",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Inner binding shadows an outer live `var`/`mut`/`^mut`/`ref` binding",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SHADOWED_DECLARATION: LintDescriptor = LintDescriptor {
    id: "shadowed_declaration",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Hir,
    summary: "Declaration or binding shadows an outer declaration, import, module item, or prelude binding",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const GLOB_IMPORT: LintDescriptor = LintDescriptor {
    id: "glob_import",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Module-level wildcard `use M::*` risks name collisions on upstream additions",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MISSING_DOC_COMMENT: LintDescriptor = LintDescriptor {
    id: "missing_doc_comment",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Syntax,
    summary: "Public declaration is missing a leading `--` documentation comment",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const NON_CANONICAL_FALLIBLE_TYPE: LintDescriptor = LintDescriptor {
    id: "non_canonical_fallible_type",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Syntax,
    summary: "Use idiomatic `!<T, E>` / `?T` instead of `Result<T, E>` / `Option<T>`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const TRAILING_CLOSURE_PIPELINE: LintDescriptor = LintDescriptor {
    id: "trailing_closure_pipeline",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Show the scope of a pipeline inside a trailing closure with braces",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNNECESSARY_CLOSURE_BRACES: LintDescriptor = LintDescriptor {
    id: "unnecessary_closure_braces",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Syntax,
    summary: "Single-expression closure `\\x -> { e }` does not need braces (when not before `|>` or `?`)",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const EXPLICIT_ALLOC_GC: LintDescriptor = LintDescriptor {
    id: "explicit_alloc_gc",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Access,
    summary: "Require explicit `@gc` / `@alloc` annotations on functions whose own body allocates",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_META: LintDescriptor = LintDescriptor {
    id: "redundant_meta",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Redundant `meta` prefix inside a compile-time context (`meta fn`, `type fn`, `meta { ... }`, `meta let`, `meta[...]`, or `meta` parameter arguments)",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const EXPLICIT_FORBID_IMPLICIT_BEHAVIOR: LintDescriptor = LintDescriptor {
    id: "explicit_forbid_implicit_behavior",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Writing `@no(panic)` / `@no(abort)` / `@no(diverge)` on named functions or file/sub `@no(...)` requires an explicit justification",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const EXPLICIT_FORBID_ALLOC_GC: LintDescriptor = LintDescriptor {
    id: "explicit_forbid_alloc_gc",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Writing `@no(gc)` / `@no(alloc)` on named functions or file/sub `@no(...)` requires an explicit justification",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};

// Perf & Complexity (6)
pub const CLONE_IN_LOOP: LintDescriptor = LintDescriptor {
    id: "clone_in_loop",
    category: LintCategory::Perf,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "Deep `clone(...)` of a loop-invariant shared object inside a loop",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const STRING_CONCAT_IN_LOOP: LintDescriptor = LintDescriptor {
    id: "string_concat_in_loop",
    category: LintCategory::Perf,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Repeated string interpolation onto an outer `var` string inside a loop (O(n²))",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const DEEP_NESTING: LintDescriptor = LintDescriptor {
    id: "deep_nesting",
    category: LintCategory::Complexity,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Control-flow nesting depth exceeds `lint.options.max_nesting`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const TOO_MANY_ARGUMENTS: LintDescriptor = LintDescriptor {
    id: "too_many_arguments",
    category: LintCategory::Complexity,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Function parameter count exceeds `lint.options.max_args`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const LARGE_FUNCTION: LintDescriptor = LintDescriptor {
    id: "large_function",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Syntax,
    summary: "Function body line count exceeds `lint.options.max_lines`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNEXPECTED_BEHAVIOR_IN_PUB: LintDescriptor = LintDescriptor {
    id: "unexpected_behavior_in_pub",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Access,
    summary: "Public function may implicitly panic, abort, or diverge",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_TYPE_PIPELINE: LintDescriptor = LintDescriptor {
    id: "prefer_type_pipeline",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Type-function call whose first parameter is a type should use `|>` pipeline syntax",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_PROOF_BASE_TYPE: LintDescriptor = LintDescriptor {
    id: "redundant_proof_base_type",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Base type before `|>` is redundant, or a leading pure range / range alias should use `:` instead of `|>`",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const PROOF_PLACEMENT: LintDescriptor = LintDescriptor {
    id: "proof_placement",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Static proof placement does not match `lint.options.proof_placement` (`signature`, `where_multi`, or `any`)",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};

pub const MISSING_RECUR_IN_UNIT_BRANCH: LintDescriptor = LintDescriptor {
    id: "missing_recur_in_unit_branch",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Branch in `()`-typed `loop` omits `recur(...)` while sibling branch recurs, silently exiting the loop",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const TRIVIAL_NON_RECURRING_LOOP: LintDescriptor = LintDescriptor {
    id: "trivial_non_recurring_loop",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`loop` contains no reachable `recur(...)` jump targeting it",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const RECUR_INVARIANT_SLOT: LintDescriptor = LintDescriptor {
    id: "recur_invariant_slot",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`loop` state slot is passed unchanged on every `recur(...)` jump and can be hoisted to an outer `let`",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const RECUR_ARG_SWAP: LintDescriptor = LintDescriptor {
    id: "recur_arg_swap",
    category: LintCategory::Correctness,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Positional `recur(...)` passes the same state binding verbatim into multiple distinct state slots",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const NAMING_CONVENTION: LintDescriptor = LintDescriptor {
    id: "naming_convention",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Identifier or `meta let` constant does not follow canonical `snake_case`, `PascalCase`, or `SCREAMING_SNAKE_CASE` naming",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNREACHABLE_MATCH_ARM: LintDescriptor = LintDescriptor {
    id: "unreachable_match_arm",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`match` arm is already covered by earlier arms and can never execute",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const ZERO_BINDING_LET: LintDescriptor = LintDescriptor {
    id: "zero_binding_let",
    category: LintCategory::Unused,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Non-wildcard `let` binding pattern introduces no names",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const IDENTITY_MATCH: LintDescriptor = LintDescriptor {
    id: "identity_match",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Access,
    summary: "Identity `match` re-wrapping `Some`/`None` or `Ok`/`Err` without provenance detachment",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const RECUR_SINGLE_CURSOR: LintDescriptor = LintDescriptor {
    id: "recur_single_cursor",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Two-endpoint `loop lo..hi as i..end` with invariant `end` can use single-cursor `loop lo..hi as i`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const RECUR_NAMED_PARTIAL_UPDATE: LintDescriptor = LintDescriptor {
    id: "recur_named_partial_update",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Positional `recur(...)` on a multi-slot loop passes multiple slots unchanged; use named `recur(slot: expr)`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SET_LEN_VIA_TO_ARRAY: LintDescriptor = LintDescriptor {
    id: "set_len_via_to_array",
    category: LintCategory::Perf,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`len(Set::to_array(s))` allocates an intermediate array; use `len(s)` directly",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_CHECKED_ACCESS_FALLBACK: LintDescriptor = LintDescriptor {
    id: "redundant_checked_access_fallback",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`xs?[i] ?? fb` or `m?[k] ?? fb` where the access is statically proved in bounds/present",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const MANUAL_ARRAY_EXTEND: LintDescriptor = LintDescriptor {
    id: "manual_array_extend",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`per`/`loop` pushing every element of `src` into `dst` can use `Array::extend`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MANUAL_ARRAY_SLICE: LintDescriptor = LintDescriptor {
    id: "manual_array_slice",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`per`/`loop` copying a contiguous subrange into a fresh array can use slicing `src[lo..hi]`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MANUAL_OPTION_COMBINATOR: LintDescriptor = LintDescriptor {
    id: "manual_option_combinator",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Manual `Option` `match` can use `Option::map`, `Option::to_result`, or `Option::and_then`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_MATCH_OVER_IF_CHAIN: LintDescriptor = LintDescriptor {
    id: "prefer_match_over_if_chain",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Nested `if ... else { if ... }` chain can be flattened into `match { ... }`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MIXED_AMBIENT_IO_AND_CAPABILITY: LintDescriptor = LintDescriptor {
    id: "mixed_ambient_io_and_capability",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Function declares both ambient `@io` and stdlib capability effects instead of bridging at the host boundary",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const UNNECESSARY_CTL_OP: LintDescriptor = LintDescriptor {
    id: "unnecessary_ctl_op",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Private `@ctl` effect operation is strictly tail-resumptive at every handler site and can be a direct `fn` op",
    fix_safety: Some(FixSafety::Assist),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const ACCIDENTAL_STACKFUL_CTL: LintDescriptor = LintDescriptor {
    id: "accidental_stackful_ctl",
    category: LintCategory::Perf,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`@ctl` handler invokes `Ctl::resume` in a non-tail position or behind an unguarded `defer`/`with`, forcing stackful fiber capture",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const IO_IN_UNTAGGED_TEST: LintDescriptor = LintDescriptor {
    id: "io_in_untagged_test",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`meta[Test::Case]` function declares `@io` without a `Test::tag(...)` attribute",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MISSING_OPEN_EFFECT_ON_CALLBACK: LintDescriptor = LintDescriptor {
    id: "missing_open_effect_on_callback",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Public callback parameter (`via` or `&..`) omits `@..` / `@&` / `<@E>`, locking callers out of effectful closures",
    fix_safety: Some(FixSafety::Assist),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const AMBIENT_IO_IN_PUB_FN: LintDescriptor = LintDescriptor {
    id: "ambient_io_in_pub_fn",
    category: LintCategory::Idiom,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Public function declares ambient `@io` instead of mockable capability effects",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MIXED_IO_AND_COMPUTATION: LintDescriptor = LintDescriptor {
    id: "mixed_io_and_computation",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "`@io` function mixes host I/O with substantial looping or branching computation",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const TOO_MANY_EFFECTS: LintDescriptor = LintDescriptor {
    id: "too_many_effects",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Function effect count exceeds `lint.options.max_effects`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PUB_UNHANDLED_CTL_EFFECT: LintDescriptor = LintDescriptor {
    id: "pub_unhandled_ctl_effect",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Public function exposes an unhandled `ctl` effect across its module boundary",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};

// Anti-nesting, Modernize, Proof-Driven & Pedantic rules (10)
pub const REDUNDANT_ELSE_AFTER_DIVERGE: LintDescriptor = LintDescriptor {
    id: "redundant_else_after_diverge",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`else` block after a diverging `if` branch can be unindented",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const INVERT_IF_TO_EARLY_EXIT: LintDescriptor = LintDescriptor {
    id: "invert_if_to_early_exit",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Long `if` body with short diverging `else` can be inverted into an early exit",
    fix_safety: Some(FixSafety::Assist),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const COLLAPSIBLE_IF_LET: LintDescriptor = LintDescriptor {
    id: "collapsible_if_let",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Nested `if` / `if let` statements can be collapsed into a `let`-chain with `&&`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const LARGE_MATCH_ARM: LintDescriptor = LintDescriptor {
    id: "large_match_arm",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Syntax,
    summary: "Match arm body exceeds `lint.options.max_match_arm_lines`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: true,
};
pub const COGNITIVE_COMPLEXITY: LintDescriptor = LintDescriptor {
    id: "cognitive_complexity",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Syntax,
    summary: "Function cognitive complexity exceeds `lint.options.max_cognitive_complexity`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: true,
};
pub const NESTED_MATCH_TO_TUPLE: LintDescriptor = LintDescriptor {
    id: "nested_match_to_tuple",
    category: LintCategory::Idiom,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Directly nested `match` on an independent pure expression can be flattened to `match (a, b)`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: true,
};
pub const PREFER_IN_RANGE: LintDescriptor = LintDescriptor {
    id: "prefer_in_range",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Bounded numeric range check (`x >= lo && x < hi` or `x < lo || x >= hi`) can use `in(x, lo..hi)` / `!in(x, lo..hi)`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_BOUNDS_CHECK: LintDescriptor = LintDescriptor {
    id: "redundant_bounds_check",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Branch condition is already statically proved always true or always false by the proof solver",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const MANUAL_RESULT_COMBINATOR: LintDescriptor = LintDescriptor {
    id: "manual_result_combinator",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`match r { Ok(v) -> Ok(expr); Err(e) -> Err(e) }` can use `Result::map`",
    fix_safety: Some(FixSafety::Assist),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_INLINE_PREDICATE: LintDescriptor = LintDescriptor {
    id: "redundant_inline_predicate",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Inline anonymous lambda predicate in static proof should be extracted to a named `type` predicate",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const EXCESSIVE_HIGHER_ORDER_TYPE_FN: LintDescriptor = LintDescriptor {
    id: "excessive_higher_order_type_fn",
    category: LintCategory::Complexity,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Higher-order `type fn(...) -> ...` signature nests beyond 2nd order",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_NOMINAL_INVARIANT_SYNTAX: LintDescriptor = LintDescriptor {
    id: "redundant_nominal_invariant_syntax",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Nominal range invariant repeats redundant base type before `|>`",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const COMPLEX_REFINEMENT_CHAIN: LintDescriptor = LintDescriptor {
    id: "complex_refinement_chain",
    category: LintCategory::Complexity,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Refinement chain stacks more than 3 `|>` predicates on a single slot",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_WHERE_PARAM: LintDescriptor = LintDescriptor {
    id: "redundant_where_param",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`where` helper explicitly threads an outer binding that is already in scope",
    fix_safety: Some(FixSafety::Assist),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const BUNDLE_UP_CAPTURES: LintDescriptor = LintDescriptor {
    id: "bundle_up_captures",
    category: LintCategory::Complexity,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`where` helper(s) capture many writable locals; bundle them into a `Writable` state record",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PARAMETER_TRAMPOLINE: LintDescriptor = LintDescriptor {
    id: "parameter_trampoline",
    category: LintCategory::Complexity,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Private helpers repeatedly forward the same live `Writable` state parameters without using them directly",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const SHARED_PARAM_CLUSTER: LintDescriptor = LintDescriptor {
    id: "shared_param_cluster",
    category: LintCategory::Complexity,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Sibling functions repeat the same concrete `Writable` state parameter cluster",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: true,
};
pub const ARRAY_CONCAT_IN_LOOP: LintDescriptor = LintDescriptor {
    id: "array_concat_in_loop",
    category: LintCategory::Perf,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Repeated `Array::concat` onto the same array inside a `per`/`loop` is O(n²); use `let mut` + `Array::push`/`Array::extend`",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const MANUAL_CLONE_VIA_EXTEND: LintDescriptor = LintDescriptor {
    id: "manual_clone_via_extend",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Copying an array via `{ let mut tmp = []; Array::extend(mut tmp, ref src); tmp }` can use `clone(ref src)`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_CHAR_LITERAL: LintDescriptor = LintDescriptor {
    id: "prefer_char_literal",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Comparing a byte value against a raw printable ASCII integer can use a character literal (e.g. `' '` or `'\\n'`)",
    fix_safety: Some(FixSafety::Assist),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const EXPLICIT_IMPLICIT_BEHAVIOR: LintDescriptor = LintDescriptor {
    id: "explicit_implicit_behavior",
    category: LintCategory::Style,
    default_level: LintLevel::Deny,
    stage: LintStage::Typed,
    summary: "Explicitly annotating implicit behaviors (`@gc`, `@panic`, `@abort`, `@diverge`) on function signatures is discouraged unless opted in",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_FORBID_EFFECT: LintDescriptor = LintDescriptor {
    id: "redundant_forbid_effect",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Closed-world function already forbids undeclared user effects without `@no(...)`",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const PREFER_PER: LintDescriptor = LintDescriptor {
    id: "prefer_per",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Range `loop lo..hi as i` with `+1` step (or `per 0..len(xs) as i` only indexing `xs[i]`) can use `per ...`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const PREFER_PRECONDITION_OVER_PANIC_GUARD: LintDescriptor = LintDescriptor {
    id: "prefer_precondition_over_panic_guard",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Leading `if <cond> { panic(...) }` guard on a private function can be expressed as a parameter refinement or `where` precondition",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_TYPE_FN_GENERIC: LintDescriptor = LintDescriptor {
    id: "redundant_type_fn_generic",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Trailing closed-type-set generic parameter in an erased `type` function is used only once as a value parameter type; inline the closed type set directly",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const SIMPLIFY_TYPE_FN: LintDescriptor = LintDescriptor {
    id: "simplify_type_fn",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Constant-bounded `int` range predicate or pure type-alias wrapper `type fn` can be written directly as a `type` alias",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_BINDING_MODE: LintDescriptor = LintDescriptor {
    id: "redundant_binding_mode",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Binding or record field already declares `ref` or `^mut`; repeating the access mode on the right-hand expression is redundant",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const PREFER_COMPREHENSION: LintDescriptor = LintDescriptor {
    id: "prefer_comprehension",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Empty mutable collection populated unconditionally by a `per` loop can use an array or map comprehension",
    fix_safety: None,
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_SLICE_BOUNDS: LintDescriptor = LintDescriptor {
    id: "redundant_slice_bounds",
    category: LintCategory::Idiom,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Redundant `0` start or `len(xs)` end in slice (`xs[0..len(xs)]` → `xs[..]`, `xs[0..hi]` → `xs[..hi]`, `xs[lo..len(xs)]` → `xs[lo..]`)",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_ITER_ALLOCATION: LintDescriptor = LintDescriptor {
    id: "redundant_iter_allocation",
    category: LintCategory::Perf,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Allocating `Map::entries`/`Map::keys`/`Set::to_array` solely to iterate without mutating the source can iterate directly with `per`",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const PREFER_COMPOUND_ASSIGN: LintDescriptor = LintDescriptor {
    id: "prefer_compound_assign",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Assignment `x = x <op> e` can use compound assignment `x <op>= e`",
    fix_safety: Some(FixSafety::Safe),
    tags: NO_TAGS,
    is_pedantic: false,
};
pub const REDUNDANT_PER_WILDCARD: LintDescriptor = LintDescriptor {
    id: "redundant_per_wildcard",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Redundant `as _` on a `per` clause; omit `as _` and write `per <src>` directly",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_UNIT_RETURN: LintDescriptor = LintDescriptor {
    id: "redundant_unit_return",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Redundant `()` in `return ()`; write bare `return` directly",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_LOOP_UNIT_ELSE: LintDescriptor = LintDescriptor {
    id: "redundant_loop_unit_else",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Syntax,
    summary: "Redundant `else { () }` on a `per` loop returning `()`",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_LOOP_INVARIANT: LintDescriptor = LintDescriptor {
    id: "redundant_loop_invariant",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Explicit loop invariant is already automatically inferred by the proof solver",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_WHERE_RECUR_MEASURE: LintDescriptor = LintDescriptor {
    id: "redundant_where_recur_measure",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Explicit `where recur(...)` termination measure is redundant because size-change termination already proves termination",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_LOOP_DIVERGE: LintDescriptor = LintDescriptor {
    id: "redundant_loop_diverge",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`loop @diverge` annotation is unnecessary because the loop is already statically proved to terminate",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_WHERE_CLAUSE: LintDescriptor = LintDescriptor {
    id: "redundant_where_clause",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Function `where` precondition is already directly entailed by parameter types or earlier `where` clauses",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_LOCAL_TYPE_ANNOTATION: LintDescriptor = LintDescriptor {
    id: "redundant_local_type_annotation",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Local `let` binding type annotation exactly duplicates the inferred initializer type",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: true,
};
pub const REDUNDANT_GENERIC_ARGS: LintDescriptor = LintDescriptor {
    id: "redundant_generic_args",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Explicit call-site generic type arguments are uniquely determined by the value arguments",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_CLOSURE_ANNOTATION: LintDescriptor = LintDescriptor {
    id: "redundant_closure_annotation",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "Closure parameter type annotation duplicates the expected callback parameter type",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_CAST: LintDescriptor = LintDescriptor {
    id: "redundant_cast",
    category: LintCategory::Style,
    default_level: LintLevel::Warn,
    stage: LintStage::Typed,
    summary: "`as T` cast targets the exact type the expression already has without relying on expected-type propagation",
    fix_safety: Some(FixSafety::Safe),
    tags: UNNECESSARY,
    is_pedantic: false,
};
pub const REDUNDANT_PRIVATE_POSTCONDITION: LintDescriptor = LintDescriptor {
    id: "redundant_private_postcondition",
    category: LintCategory::Style,
    default_level: LintLevel::Allow,
    stage: LintStage::Typed,
    summary: "Private function `where -> ...` postcondition is already automatically inferred by the private exit summary",
    fix_safety: None,
    tags: UNNECESSARY,
    is_pedantic: true,
};

pub const ALL_LINTS: &[&LintDescriptor] = &[
    &CANNOT_SUPPRESS_ERROR,
    &EXPLICIT_IMPLICIT_BEHAVIOR,
    &REDUNDANT_FORBID_EFFECT,
    &UNKNOWN_LINT_RULE,
    &UNFULFILLED_EXPECT,
    &UNUSED_LINT_ALLOW,
    &MALFORMED_LINT_DIRECTIVE,
    &SELF_COMPARISON,
    &SELF_ASSIGNMENT,
    &IDENTICAL_BRANCHES,
    &ERASING_OP,
    &SUSPICIOUS_EMPTY_DEFER,
    &UNUSED_EFFECT_HANDLER,
    &REDUNDANT_WITH_SHADOW,
    &UNUSED_PURE_EXPR,
    &IGNORED_OPTION_RESULT,
    &UNVERIFIED_FFI_CONTRACT,
    &SILENT_RANGE_FALLBACK,
    &UNNAMED_LARGE_BOUND,
    &MAY_ABORT,
    &MAY_DIVERGE,
    &UNUSED_IMPORT,
    &UNUSED_BINDING,
    &UNUSED_PARAM,
    &UNUSED_PRIVATE_ITEM,
    &UNREACHABLE_PUB,
    &UNREACHABLE_CODE,
    &UNUSED_GENERIC_PARAM,
    &REDUNDANT_CLONE,
    &NOOP_DERIVE,
    &PREFER_ACCESSOR_SHORTHAND,
    &PREFER_SHORTHAND_RECORD,
    &MANUAL_QUESTION_MARK,
    &MANUAL_FALLBACK,
    &MANUAL_SAFE_NAV,
    &PREFER_LET_ELSE,
    &REDUNDANT_LET_DISCARD,
    &REDUNDANT_BOOL_BRANCH,
    &MATCH_ON_BOOL,
    &SINGLE_ARM_MATCH,
    &COLLAPSIBLE_IF,
    &NEEDLESS_RETURN,
    &REDUNDANT_LEAVE,
    &REDUNDANT_ONWARD,
    &REDUNDANT_TRAILING_PARENS,
    &REDUNDANT_CLOSURE,
    &NEEDLESS_NOMINAL_ROUNDTRIP,
    &REDUNDANT_CHECKED_ACCESS,
    &EXPLICIT_PANIC,
    &PANIC_IN_FALLIBLE_FN,
    &IMPORT_ORDER,
    &DUPLICATE_IMPORT_MODULE,
    &REDUNDANT_IMPORT_ALIAS,
    &REDUNDANT_TYPE_QUALIFICATION,
    &REDUNDANT_MODULE_TYPE_IMPORT,
    &REDUNDANT_PRELUDE_IMPORT,
    &REDUNDANT_VARIANT_PARENS,
    &REDUNDANT_WILDCARDS,
    &REDUNDANT_PARENS,
    &SHADOWED_LIVE_BINDING,
    &SHADOWED_DECLARATION,
    &GLOB_IMPORT,
    &MISSING_DOC_COMMENT,
    &NON_CANONICAL_FALLIBLE_TYPE,
    &UNNECESSARY_CLOSURE_BRACES,
    &TRAILING_CLOSURE_PIPELINE,
    &EXPLICIT_ALLOC_GC,
    &REDUNDANT_META,
    &EXPLICIT_FORBID_IMPLICIT_BEHAVIOR,
    &EXPLICIT_FORBID_ALLOC_GC,
    &CLONE_IN_LOOP,
    &STRING_CONCAT_IN_LOOP,
    &DEEP_NESTING,
    &TOO_MANY_ARGUMENTS,
    &LARGE_FUNCTION,
    &UNEXPECTED_BEHAVIOR_IN_PUB,
    &PREFER_TYPE_PIPELINE,
    &REDUNDANT_PROOF_BASE_TYPE,
    &PROOF_PLACEMENT,
    &MISSING_RECUR_IN_UNIT_BRANCH,
    &TRIVIAL_NON_RECURRING_LOOP,
    &RECUR_INVARIANT_SLOT,
    &RECUR_ARG_SWAP,
    &NAMING_CONVENTION,
    &UNREACHABLE_MATCH_ARM,
    &ZERO_BINDING_LET,
    &IDENTITY_MATCH,
    &RECUR_SINGLE_CURSOR,
    &RECUR_NAMED_PARTIAL_UPDATE,
    &SET_LEN_VIA_TO_ARRAY,
    &REDUNDANT_CHECKED_ACCESS_FALLBACK,
    &MANUAL_ARRAY_EXTEND,
    &MANUAL_ARRAY_SLICE,
    &MANUAL_OPTION_COMBINATOR,
    &PREFER_MATCH_OVER_IF_CHAIN,
    &MIXED_AMBIENT_IO_AND_CAPABILITY,
    &UNNECESSARY_CTL_OP,
    &ACCIDENTAL_STACKFUL_CTL,
    &IO_IN_UNTAGGED_TEST,
    &MISSING_OPEN_EFFECT_ON_CALLBACK,
    &AMBIENT_IO_IN_PUB_FN,
    &MIXED_IO_AND_COMPUTATION,
    &TOO_MANY_EFFECTS,
    &PUB_UNHANDLED_CTL_EFFECT,
    &REDUNDANT_ELSE_AFTER_DIVERGE,
    &INVERT_IF_TO_EARLY_EXIT,
    &COLLAPSIBLE_IF_LET,
    &LARGE_MATCH_ARM,
    &COGNITIVE_COMPLEXITY,
    &NESTED_MATCH_TO_TUPLE,
    &PREFER_IN_RANGE,
    &REDUNDANT_BOUNDS_CHECK,
    &MANUAL_RESULT_COMBINATOR,
    &REDUNDANT_INLINE_PREDICATE,
    &EXCESSIVE_HIGHER_ORDER_TYPE_FN,
    &REDUNDANT_NOMINAL_INVARIANT_SYNTAX,
    &COMPLEX_REFINEMENT_CHAIN,
    &REDUNDANT_WHERE_PARAM,
    &BUNDLE_UP_CAPTURES,
    &PARAMETER_TRAMPOLINE,
    &SHARED_PARAM_CLUSTER,
    &ARRAY_CONCAT_IN_LOOP,
    &MANUAL_CLONE_VIA_EXTEND,
    &PREFER_CHAR_LITERAL,
    &UNHANDLED_PANIC_IN_MAIN,
    &NESTED_ANGLE_GENERIC_ARG,
    &PREFER_OPEN_BOTH,
    &PREFER_PER,
    &PREFER_PRECONDITION_OVER_PANIC_GUARD,
    &REDUNDANT_TYPE_FN_GENERIC,
    &SIMPLIFY_TYPE_FN,
    &REDUNDANT_BINDING_MODE,
    &PREFER_COMPREHENSION,
    &REDUNDANT_SLICE_BOUNDS,
    &REDUNDANT_ITER_ALLOCATION,
    &PREFER_COMPOUND_ASSIGN,
    &REDUNDANT_PER_WILDCARD,
    &REDUNDANT_UNIT_RETURN,
    &REDUNDANT_LOOP_UNIT_ELSE,
    &REDUNDANT_LOOP_INVARIANT,
    &REDUNDANT_WHERE_RECUR_MEASURE,
    &REDUNDANT_LOOP_DIVERGE,
    &REDUNDANT_WHERE_CLAUSE,
    &REDUNDANT_LOCAL_TYPE_ANNOTATION,
    &REDUNDANT_GENERIC_ARGS,
    &REDUNDANT_CLOSURE_ANNOTATION,
    &REDUNDANT_CAST,
    &REDUNDANT_PRIVATE_POSTCONDITION,
];

pub fn find_rule(id: &str) -> Option<&'static LintDescriptor> {
    ALL_LINTS.iter().copied().find(|d| d.id == id)
}

pub fn is_compiler_error_code(key: &str) -> bool {
    key.parse::<lang_source::diag::Code>().is_ok()
}

pub fn suggest_rule(input: &str) -> Option<&'static str> {
    let mut best: Option<(&'static str, usize)> = None;
    for desc in ALL_LINTS {
        let d = edit_distance(input, desc.id);
        if d <= 3 && best.is_none_or(|(_, bd)| d < bd) {
            best = Some((desc.id, d));
        }
    }
    for cat in LintCategory::ALL {
        let name = cat.as_str();
        let d = edit_distance(input, name);
        if d <= 3 && best.is_none_or(|(_, bd)| d < bd) {
            best = Some((name, d));
        }
    }
    best.map(|(s, _)| s)
}

fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut curr = vec![0usize; b.len() + 1];
    for (i, &ca) in a.iter().enumerate() {
        if let Some(slot) = curr.first_mut() {
            *slot = i + 1;
        }
        for (j, &cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            let del = prev.get(j + 1).copied().unwrap_or(usize::MAX) + 1;
            let ins = curr.get(j).copied().unwrap_or(usize::MAX) + 1;
            let sub = prev.get(j).copied().unwrap_or(usize::MAX) + cost;
            if let Some(slot) = curr.get_mut(j + 1) {
                *slot = del.min(ins).min(sub);
            }
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev.last().copied().unwrap_or(usize::MAX)
}
