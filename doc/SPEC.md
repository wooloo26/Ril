# The Ril Language Specification

**Version:** 0.1.0  
**Status:** Canonical Reference Specification  
**Format:** Code-First Normative Document  

---

## Overview and Document Conventions

This specification defines Ril's syntax, static semantics, access modes, state and provenance tracking, one-shot algebraic effects, deferred cleanup, abstract-machine execution, and diagnostic error codes.

- **Normative force**: Grammar productions, rule tables, judgment forms, and inline code comments (`-- OK`, `-- Error [EXXXX]`, `-- Panics`) are normative. **Must** / **must not** state requirements; **may** permits an alternative.
- **Snippets**: Every ```` ```ril ```` block is a self-contained, type- and access-checked normative example unless prefixed with `-- File:` (module file) or `-- Context:` (imports an earlier `-- File:` block). Commented `-- ... -- Error [EXXXX]` lines specify rejected forms.

| Concept | Ril meaning |
| :--- | :--- |
| Slot vs. access mode | `let` (fixed/pinned) and `var` (reassignable) govern slot replacement; immutable (unmarked), `ref`, `mut`, `^mut`, and `new` govern access authority |
| Provenance & `new` | `new` marks unbound newly constructed `SharedObject` graphs (plus exiting-scope promotion of pinned `let mut` locals and `new` parameters at block/function exit); targets choose access modes for `new` subgraphs while nested existing sources retain their authority and aliases |
| Value vs. shared object | `bool`, `int`, `f64`, `str`, `bytes`, `()`, `never`, unit nominals, and nominal wrappers over value types copy by value; records, nonempty tuples, collections, sums, and wrappers over shared objects have automatically reclaimed object identity |
| Records & constructors | Anonymous records and record type aliases attach `.{...}` (`Alias.{ id: 1 }`); sum variants are default-qualified (`Shape::Rect(10.0, 20.0)`; prelude `Ok(42)`, `Some(x)`) with tight `(...)`; payload nominal types wrap via tight `::(...)` (`UserId::(42)`, `User::(.{ id: 1 })`) |
| Type forms | `type A = B` is a transparent type alias (or named closed type set `type Orderable = int \| f64 \| str \| bytes`); `type A` / `type A(B)` is an erased nominal type; representation visibility is unified via `sub` (transparent only inside the exact defining file or `sub`, sealed outside) and `pkg` (transparent across the defining package, sealed outside) on nominal payloads `type A(sub B)` / `type A(pkg B)`, root nominal record fields `.{ sub var pos: int }`, and sums `type S sub { ... }`; `linear type` marks must-consume linear types; first-class refinement (`A \|> P`, `A \|> (expr)`), range (`0..n`, `1..=65535`), sized-array (`[n]T`, `[mut; n]T`), homogeneous literal-union (`"GET" \| "POST"`), and singleton (`n`, `In<k, m>`) types carry zero runtime overhead; non-linear payload nominal types admit static refinement invariants (`type Port(1..=65535)`, plus `sub`-sealed mutable invariants with Pack/Unpack verification) |
| Reachable authority use | `var` requires slot replacement, `mut` requires writable use, `^mut` parameters require surviving retention, and named effect/state clauses must be minimal (`E0527`, `E0529`, `E0626`) |
| `where` & static layer | The static layer has two exits: `meta fn`/`meta let` materializes compile-time constants into runtime code (`meta expr`/`meta if`/`meta match`), while erased `type` functions return types or erased scalar predicates/values with zero runtime cost. Braceless `where` hoists helper declarations (`type`, `fn`, `meta fn`, block `eff`, guard-`match` `let`) and contract/termination predicates (`Rank<...>`); `\|>` attaches erased predicates and `(expr)` refinements on types, generic parameters, function parameters/returns, immutable `let` bindings, and nominal types |
| Purity, effects & defects | Purity excludes outward effects and non-pure state obligations; `eff` separates direct `fn` ops from one-shot algebraic `ctl` ops, `@io` is the built-in system effect, and defects unwind active `defer` statements LIFO |

### Ril at a Glance

```ril
type Cell = .{ var count: int }
eff Clock { fn now_ms() -> int }

-- Access modes flow through generic calls ('via' / 'infer') and '&return(...)'.
fn relay<T>(via x: T) -> infer T { let via y = x; y }
fn bump(mut c: Cell) -> () { c.count += 1 }
fn share_in_list(^mut c: Cell) &^mut &return(^mut c) -> new [^mut; 1]Cell { [^mut c] }
fn stamp(ref c: Cell) @Clock -> str { "{Clock::now_ms()}:{c.count}" }

fn demo() -> str {
    let mut cell = Cell.{ count: 1 }           -- Unshared writable 'new'-qualified local
    bump(mut cell)                             -- Call-scoped write; explicit 'mut' marker
    let mut shared = share_in_list(^mut cell)  -- Unshared 'new' sized list holding shared '^mut' cell
    shared[0].count += 1                       -- Proved in-bounds by '[^mut; 1]Cell'; updates 'cell.count' to 3

    let snap = clone(ref cell)                 -- Isolated deeply immutable snapshot
    let mut next = relay({
        let mut staged = Cell.{ count: snap.count }
        bump(mut staged)                       -- Confined local write before exiting-scope promotion
        staged                                 -- Promotes to unbound 'new Cell' on block exit
    })
    bump(mut next)                             -- Updates 'next.count' to 5
    assert(snap.count == 3 && next.count == 5)

    with Clock::now_ms = \-> 1700              -- Statement-level effect handler (dynamic stack dispatch)
    stamp(ref next)                            -- "1700:5"
}
```

| Mode | Meaning | Write? | Aliases? |
| :---: | :--- | :---: | :--- |
| *(plain)* | Deeply immutable snapshot or value copy | No | Freely aliased; zero live writers |
| `ref` | Live read-only view | No | Observes a live or immutable object |
| `mut` | Unshared writable (or call-scoped write) | Yes | No overlapping writes or reads during call |
| `^mut` | Shared writable | Yes | Explicitly acknowledged surviving shared writers |
| `new` | Unbound newly constructed `SharedObject` subgraph | Target chooses | No outside aliases into `new` subgraph; promoted on scope exit |

---

## Table of Contents

- [The Ril Language Specification](#the-ril-language-specification)
  - [Overview and Document Conventions](#overview-and-document-conventions)
    - [Ril at a Glance](#ril-at-a-glance)
  - [Conformance, Abstract Machine, and Failure Model](#conformance-abstract-machine-and-failure-model)
    - [Grammar Notation](#grammar-notation)
    - [Program Conformance](#program-conformance)
    - [Diagnostic Classification](#diagnostic-classification)
    - [Abstract Machine and Memory Semantics](#abstract-machine-and-memory-semantics)
    - [Failure Model and Purity](#failure-model-and-purity)
    - [Runtime Failure Conditions](#runtime-failure-conditions)
  - [Lexical Structure and Source Layout](#lexical-structure-and-source-layout)
    - [Character Set and Encoding](#character-set-and-encoding)
    - [Comments](#comments)
    - [Whitespace and Layout Rules](#whitespace-and-layout-rules)
    - [Syntactic Diagnostic Conditions](#syntactic-diagnostic-conditions)
    - [Identifiers and Casing Invariants](#identifiers-and-casing-invariants)
    - [Keywords](#keywords)
    - [Numeric Literals](#numeric-literals)
    - [Text and Byte Literals](#text-and-byte-literals)
    - [Boolean and Unit Literals](#boolean-and-unit-literals)
  - [Type System and Representation Visibility](#type-system-and-representation-visibility)
    - [Value Types](#value-types)
    - [Shared Object Types](#shared-object-types)
    - [Record Types and Open Record Tails](#record-types-and-open-record-tails)
    - [Array, Map, Set, and Tuple Types](#array-map-set-and-tuple-types)
    - [Sum Types and Variant Spreading](#sum-types-and-variant-spreading)
    - [Nominal Types, Type Aliases, and Representation Visibility](#nominal-types-type-aliases-and-representation-visibility)
    - [Dependent, Range, Sized-Array, and Literal Types](#dependent-range-sized-array-and-literal-types)
    - [Type Identity and Subtyping](#type-identity-and-subtyping)
    - [Generic Parameters, Defaults, and Static Kinds](#generic-parameters-defaults-and-static-kinds)
    - [Type Definition Boundaries](#type-definition-boundaries)
  - [Bindings, Expressions, Control Flow, and Pattern Matching](#bindings-expressions-control-flow-and-pattern-matching)
    - [Binding Modes and Storage Matrix](#binding-modes-and-storage-matrix)
    - [Immutable, Mutable, Shared, and Read-Only View Bindings](#immutable-mutable-shared-and-read-only-view-bindings)
    - [Expression Grammar and Precedence](#expression-grammar-and-precedence)
    - [Arithmetic, Bitwise, Relational, and Logical Operators](#arithmetic-bitwise-relational-and-logical-operators)
    - [Indexing, Slicing, and Static Field Projection](#indexing-slicing-and-static-field-projection)
    - [Text and Byte Operations](#text-and-byte-operations)
    - [Pipeline and Fallible Operators](#pipeline-and-fallible-operators)
    - [Record Construction and Assignments](#record-construction-and-assignments)
    - [Block Expressions and Local Declarations](#block-expressions-and-local-declarations)
    - [Conditional and Loop Expressions](#conditional-and-loop-expressions)
    - [Let-Else Bindings](#let-else-bindings)
    - [Pattern Matching](#pattern-matching)
    - [Flow-Sensitive Type Narrowing](#flow-sensitive-type-narrowing)
  - [Functions, Closures, and Callables](#functions-closures-and-callables)
    - [Named Function Declarations and Contrast Matrix](#named-function-declarations-and-contrast-matrix)
    - [Parameter Modes, Caller Obligations, and Defaults](#parameter-modes-caller-obligations-and-defaults)
    - [Return Construction, Access Modes, and Sources](#return-construction-access-modes-and-sources)
    - [Callable Types and Signatures](#callable-types-and-signatures)
    - [Anonymous Functions, Trailing Closures, and Projection Accessors](#anonymous-functions-trailing-closures-and-projection-accessors)
    - [Closures and Lexical Environments](#closures-and-lexical-environments)
  - [Access Modes, State, and Provenance](#access-modes-state-and-provenance)
    - [Complete Provenance and Required Annotations](#complete-provenance-and-required-annotations)
    - [Deep Immutability](#deep-immutability)
    - [New-Qualified Locals and Mode-Preserving Reception](#new-qualified-locals-and-mode-preserving-reception)
    - [Reachable Authority Use](#reachable-authority-use)
    - [Local State Containment, Parameter Mutation, and Sharing](#local-state-containment-parameter-mutation-and-sharing)
    - [State Groups and Captured Layers](#state-groups-and-captured-layers)
    - [Exclusivity and Authority-Escalation Matrix](#exclusivity-and-authority-escalation-matrix)
    - [Access Mode Inference with via and infer](#access-mode-inference-with-via-and-infer)
    - [Functional Updates via Derive](#functional-updates-via-derive)
  - [Effects, Continuations, Deferred Cleanup, and Linear Obligations](#effects-continuations-deferred-cleanup-and-linear-obligations)
    - [Effect Declarations and Handlers](#effect-declarations-and-handlers)
    - [Built-in System Effect](#built-in-system-effect)
    - [Deferred Cleanup Statements (`defer`)](#deferred-cleanup-statements-defer)
    - [Mandatory Inspection of Fallible Results and Must-Consume Linear Values](#mandatory-inspection-of-fallible-results-and-must-consume-linear-values)
    - [Panic Recovery with `Panic::recover`](#panic-recovery-with-panicrecover)
  - [Static Computation, Refinements, and Introspection](#static-computation-refinements-and-introspection)
    - [Disjoint Call Families and Branch Pruning](#disjoint-call-families-and-branch-pruning)
    - [Pure Type Functions and Result Restrictions](#pure-type-functions-and-result-restrictions)
    - [Static Refinements, Termination, and the Layered Proof Solver](#static-refinements-termination-and-the-layered-proof-solver)
    - [Static Type Values and Type Quotation](#static-type-values-and-type-quotation)
    - [Structural Type Pattern Matching](#structural-type-pattern-matching)
    - [Static Introspection](#static-introspection)
    - [Declaration Metadata Attributes](#declaration-metadata-attributes)
  - [Modules, Packages, Visibility, and Prelude](#modules-packages-visibility-and-prelude)
    - [Modules and Compilation Units](#modules-and-compilation-units)
    - [Module Imports and Visibility](#module-imports-and-visibility)
    - [Program Entry Point](#program-entry-point)
    - [Prelude Scope](#prelude-scope)
  - [Formal Static Semantics and Type Kernel](#formal-static-semantics-and-type-kernel)
    - [Static Contexts and Judgment Forms](#static-contexts-and-judgment-forms)
    - [Type Formation and Binding](#type-formation-and-binding)
    - [Type Equivalence and Recursive Types](#type-equivalence-and-recursive-types)
    - [Subtyping, Reception, and Callable Compatibility](#subtyping-reception-and-callable-compatibility)
    - [Bidirectional Expression Checking](#bidirectional-expression-checking)
    - [Structural Joins and Normal Completion](#structural-joins-and-normal-completion)
    - [Generic Type Facts and Definition Checking](#generic-type-facts-and-definition-checking)
    - [Authority, Calls, and Provenance Operations](#authority-calls-and-provenance-operations)
    - [Recursive Summaries and Non-Circular Inference](#recursive-summaries-and-non-circular-inference)
    - [Phase Checking and Static Evaluation](#phase-checking-and-static-evaluation)
    - [Semantic Interfaces and Diagnostic Boundaries](#semantic-interfaces-and-diagnostic-boundaries)
  - [Diagnostic Error Codes Summary](#diagnostic-error-codes-summary)
    - [Source Text, Identifiers, and Syntax](#source-text-identifiers-and-syntax)
    - [Names, Initialization, and Field Identity](#names-initialization-and-field-identity)
    - [Types, Expressions, Generics, and Patterns](#types-expressions-generics-and-patterns)
    - [Parameters, Argument Modes, and Defaults](#parameters-argument-modes-and-defaults)
    - [Bindings, State, Access Modes, and Deferred Cleanup](#bindings-state-access-modes-and-deferred-cleanup)
    - [Effects, Continuations, and Escape](#effects-continuations-and-escape)
    - [Declaration Contexts, Control Flow, and Fallible Values](#declaration-contexts-control-flow-and-fallible-values)
    - [Static Computation](#static-computation)
    - [Module Forms and Entry Points](#module-forms-and-entry-points)

---

## Conformance, Abstract Machine, and Failure Model

### Grammar Notation

Grammar productions use EBNF. Compact bracket expressions containing ranges, negation, or escapes denote lexical character classes; other `[ ... ]` forms denote optional syntax. `Newline` and `EOF` denote line end and source end.

```ebnf
Production  ::= Expression
Choice      ::= A | B
Sequence    ::= A B
Optional    ::= [ A ]
Repetition  ::= { A }
OneOrMore   ::= A+
Terminal    ::= "literal" | 'literal'
Grouping    ::= ( A B )
```

```ril
let x = 42                             -- OK
-- let y: str = 42                     -- Error [E0301]: expected 'str', found 'int'
let arr = [1, 2]
-- let out = arr[5]                    -- Error [E0362]: index 5 not proved in bounds for length 2
-- assert(arr[0] == 99)                -- Panics: assertion failed
```

### Program Conformance

A conforming Ril implementation must:
1. Accept all programs satisfying the grammar and static judgments within the configured static-evaluation budget.
2. Reject invalid programs with the assigned diagnostic code.
3. Preserve left-to-right operand evaluation, value/shared-object semantics, LIFO scope cleanup, and modular provenance checking across interfaces.

This specification defines static validity and observable abstract-machine behavior. Any execution strategy, memory management or allocation strategy, generic instantiation strategy, or internal analysis representation conforms provided every observable result and diagnostic matches.

### Diagnostic Classification

```ril
let valid_unused = 1                   -- OK
-- let bad_type: str = 1               -- Error [E0301]
-- let bad_div = 1 / 0                 -- Error [E0361]: zero or unproved divisor
meta fn static_ratio(d: int) -> int {
    if d == 0 { panic("division by zero") }
    1 / d                              -- Proved non-zero by preceding guard
}
-- meta let Q = static_ratio(0)        -- Error [E0831]: panic during static evaluation
```

Specific diagnostics take precedence over general syntax (`E0120`) or type mismatch (`E0301`) codes. Diagnostic message text is illustrative; error codes and triggering conditions are normative.

### Abstract Machine and Memory Semantics

Operands and call arguments evaluate strictly left-to-right; short-circuit operators (`&&`, `||`, `??`, `?.`, `?[`) and control transfers (`return`, `recur(...)`, `?`) skip unevaluated operands.

```ril
let mut trace: []int = []
let ^mut log = \n: int -> { Array::push(mut trace, n); n }
let total = log(1) + log(2) * log(3)
assert(total == 7 && trace == [1, 2, 3])
```

| Memory property | Requirement |
| :--- | :--- |
| Automatic reclamation | Unreachable shared-object graphs, including cycles, are reclaimed automatically without executing user code |
| Location-independent identity | Object identity, aliasing, and active `ref`/`mut`/`^mut` relations are independent of physical memory layout or relocation |
| Deterministic cleanup | `defer` executes deterministically on scope exit and unwinding, independent of automatic reclamation; object liveness grants no write authority |

### Failure Model and Purity

```ril
fn parse_port(s: str) -> new !<int, str> {
    if s == "" { Err("empty port") } else { Ok(8080) }
}

fn connect_port(raw: str) -> new !<int, str> {
    let port = parse_port(raw)?        -- OK: propagates Err
    Ok(port)
}
-- parse_port("80")                    -- Error [E0720]: uninspected Result
```

1. **Fallible results (`!<T, E>` / `Result<T, E>` and `?T` / `Option<T>`)**: Expected domain failures are values. Every `Result` must be inspected, matched, or propagated via `?` (`E0720`).
2. **Defects (`panic` / `assert`)**: Trigger deterministic LIFO unwinding of active `defer` statements without requiring explicit source-level signature annotations. `Panic::recover` (`use std/panic`) isolates panics as `!<T, Panic::Error>`. Panicking inside a `defer` body is statically rejected (`E0627`).
3. **Purity & Implicit Behavioral Analysis**: A callable with no writable parameters (`mut`/`^mut`), empty outward effects, and empty outward state obligations after local containment is observationally pure (deterministic, free of host I/O and external mutation). Immutable return-source clauses (`&return(x)`) add no state effect. `never` denotes computations that never complete normally. Interprocedural static analysis tracks implicit `@panic` (reachable panics), `@abort` (strictly developer-controllable unrecoverable aborts: runtime recursive call cycles and unbounded `int` left shifts not proved in `0..=64` — `recur` compiles to constant-space jumps and never incurs stack-overflow `@abort`, while `E0627` statically prevents panics inside user `defer` bodies), and `@diverge` (potential non-termination via `recur` loops not proved terminating by `where Rank<...>` or automatic GC-cycle-safe structural/size-change termination, unproved recursion, unknown indirect calls, or blocking/non-returning host operations); these implicit facts are surfaced in tooling (`ril inspect` and lightweight inline `@abort`/`@diverge` tags on the effect row in LSP) and are not written in source signatures.

### Runtime Failure Conditions

| Condition | Outcome |
| :--- | :--- |
| Integer `/` or `%` without static `b != 0` proof, or `<<`/`>>` without static `k >= 0` proof | Compile-time error `E0361` (prove via `NonZero` / `Nat` / `Positive` types, `if`/`recur`/`match` narrowing, or runtime guards) |
| Array/bytes/slice/map `xs[i]`, `b[i]`, `xs[i] = v`, `s[a..b]`, `m[k]` (read or `m[k] += v`), `Array::{swap,insert,remove}`, or `String::scalar_at` without static bounds/membership proof | Compile-time error `E0362` (prove via `0..n`/`[n]T`/`InBounds`/`Between`/`LenEq`/`NonEmpty`/`In`, `if`/`recur`/`match` narrowing, or use boundary `xs?[i]`/`b?[i]`/`s?[a..b]`/`m?[k]`/`Array::{first,last}`) |
| `if` without `else`, or `match` / guard `match` not statically exhaustive | Compile-time error `E0351`/`E0303`; solver-proved `unsat` implicit `else`, residual `match` fallthrough, block tail, and irrefutable `let` patterns introduce no `@panic`/`@abort`/`@diverge` |
| `panic(msg)` or false `assert(cond)` | LIFO panic unwinding (`E0830`/`E0831` in static evaluation) |
| Panicking operation or callee inside `defer` | Compile-time error `E0627` (statically eliminates `defer` double-panic abort) |
| Unrecoverable runtime abort (unbounded recursive call depth, unbounded left-shift allocation, or internal double-panic during unwinding) | Uncatchable process **abort** (tracked as implicit `@abort`) |

---

## Lexical Structure and Source Layout

### Character Set and Encoding

Source files must be valid UTF-8 (`E0104` on ill-formed UTF-8 or BOM). CRLF (`\r\n`) normalizes to LF (`\n`). Disallowed control characters (U+0000..U+001F except Tab U+0009 and LF U+000A, including standalone CR U+000D; plus U+007F and bidirectional override controls U+202A..U+202E, U+2066..U+2069) outside literals/comments are rejected with `E0105`.

### Comments

Ril uses single-line `--` comments exclusively (no `{- ... -}` block comments), avoiding delimiter ambiguity with `{` followed by unary `-` (e.g., `fn neg() -> int {-1}`). Consecutive `--` lines immediately preceding a declaration form its doc comment (supporting fenced ```` ```ril ```` examples).

```ebnf
LineComment ::= "--" { SourceChar } Newline
```

```ril
-- Invalid UTF-8 byte sequence or UTF-8 BOM at file start -> Error [E0104]
-- Control character U+0007 or bidi override outside literal -> Error [E0105]
fn neg() -> int {-1}
```

### Whitespace and Layout Rules

Spaces (` `) and tabs (`\t`) separate tokens. Bare `{ ... }` blocks (`Block`, `sub`, `with`, `eff`, `match`, `type Sum`) and `where` clauses separate items with `;` or `Newline`; `( ... )`, `[ ... ]`, `.{ ... }`, and `< ... >` separate items with `,` and ignore newlines.

```ril
-- Tightly attached delimiters vs. spaced operators:
type User = .{ id: int }
fn f<T>(value: T) -> T { value }
let xs = [1, 2]
let a = 0; let b = 2; let c = 1
let user = User.{ id: 1 }              -- Tight '.{' attaches to 'User'
let pair = f<int>(xs[0])               -- Tight '<', '(', and '['
let cmp  = a < b && b > c              -- Spaced '<' / '>' are relational comparisons
meta let SAME = <!<int, str>>==<!<int, str>> -- Each committed '>' closes one '<'

-- Multi-line continuation on pipeline and field access:
type ParsedUser = .{ name: str }
fn parse_user(raw: str) -> new !<ParsedUser, str> { Ok(ParsedUser.{ name: raw }) }
fn read_label(raw: str) -> new !<str, str> {
    let label = raw
        |> parse_user?
        .name
    Ok(label)
}
```

- **Line continuation**: A newline does **not** emit `Separator` when:
  - the previous token is an operator (`+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `|>`, `as`, `??`, `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`, `->`, `:`, `,`, `.`, `?.`, `::`);
  - inside unclosed `( ... )`, `[ ... ]`, `.{ ... }`, or committed `< ... >` / `!< ... >`;
  - the next line starts with `.field` (not `.{`), `?.field`, `|>`, `as`, `??`, `else`, `@`, `&`, `->`, or signature `where` (`use`, `with`, and `defer` never continue a preceding line; inside `{ ... }`, `where` opens `BlockWhereClause`).
- **Tight lexical attachment** (no intervening whitespace or newline):
  - Calls/constructors `f(x)`, `Ok(42)`, `Circle(f64)`; indexing `xs[i]`, `xs?[i]`; nominal unwrap `x::_`; postfix propagation `x?`; string slice patterns `str[...]`; named records `User.{ id: 1 }`; result types `!<T, E>`.
  - Raw string/byte prefixes `#"`, `bytes"`, `bytes#"`.
  - Effect/state annotations `@io`, `@Clock`, `&^mut`, `&capture`, `&up`, `&up(`, `&return(` (`@&` only when `&` is not followed by a state keyword).
- **Committed `< ... >`**:
  - `<` commits as a delimiter in type/pattern/effect positions, at the start of an expression operand (`<TypeExpression>`), and when tightly attached after an identifier (`f<T>(x)`, `State<int>::get()`) with a matching `>` at the same delimiter depth not immediately followed by an operand start, a non-tight delimiter, or glued `=` (`>=`).
  - Spaced `a < b` (and tight comparisons such as `a<b && c>d` or `a<b && c>=d`) parses as relational `<`. Closing a committed `< ... >` or `!< ... >` consumes one `>` character.

### Syntactic Diagnostic Conditions

| Code | Triggering condition |
| :---: | :--- |
| `E0120` | Unexpected token in the current syntactic production |
| `E0121` | Unexpected `EOF` while a construct remains incomplete |
| `E0122` | Unclosed `(`, `[`, `{`, `.{`, or committed `<` / `!<` delimiter |
| `E0123` | Mismatched closing delimiter (`)`, `]`, `}`) |
| `E0124` | Omitted mandatory delimiter or separator token (`->`, `=`, `:`) |

```ril
type Res { Ok(int); Ready }
let a = Res::Ok(42)                    -- OK
let b = Res::Ready                     -- OK
-- let bad_tok = @                     -- Error [E0120]: unexpected token
-- let bad_eof = 1 +                   -- Error [E0121]: unexpected EOF
-- let bad_open = (1 + 2               -- Error [E0122]: unclosed '('
-- let bad_mismatch = [1, 2)           -- Error [E0123]: mismatched delimiter ')'
-- fn bad_sep(x int) -> int { x }      -- Error [E0124]: missing ':'
```

### Identifiers and Casing Invariants

Ril assigns distinct syntactic roles by ASCII casing (`E0101` wrong role, `E0102` invalid derived module name; word-internal casing style such as `HTTPServer`, `camelCase`, `user__name`, or lowercase `meta let` is enforced by the default `naming_convention` lint):

```ril
type HttpServer = .{ port: int }       -- OK: title-cased acronym PascalCase
let local_port = 8080                  -- OK: snake_case local binding
meta let MAX_RETRY = 3                 -- OK: SCREAMING_SNAKE_CASE constant
```

```ril
-- Rejected casing and resolution cases:
-- type HTTPServer = .{ port: int }    -- Lint [naming_convention]: acronym should be title-cased ('HttpServer')
-- let badCamel = 1                    -- Lint [naming_convention]: mixed camelCase discouraged
-- let user__name = "Ada"              -- Lint [naming_convention]: consecutive underscores discouraged
-- meta let max_retry = 3              -- Error [E0101]: 'meta let' requires SCREAMING_SNAKE_CASE
-- type user_doc = .{ id: int }        -- Error [E0101]: type identifier must be PascalCase
-- let Some(USER_ID) = Some(1)         -- Error [E0103]: uppercase identifier in pattern binding position
-- meta let MAX_RETRY = 4              -- Error [E0203]: duplicate declaration in same scope
-- let ghost = missing_name            -- Error [E0204]: unresolved identifier
-- type A { Dup }; type B { Dup }; let _ = (A::Dup, B::Dup) -- OK: variants live in their sum's namespace
-- let _ = Dup                         -- Error [E0204]: unqualified variant requires explicit 'use A::Dup'
-- let _ = 1; let bad_wild = _         -- Error [E0322]: '_' cannot be read as an expression
```

| Casing | Syntax & roles |
| :--- | :--- |
| `PascalCase` | Single `[A-Z]` (`T`, `M`), `[A-Z]` followed only by digits (`T1`, `V2`), or `[A-Z]` with at least one lowercase letter (`UserId`, `HttpServer`, `Sha256`, `V2Beta`; canonical title-cased `_`-free style checked by `naming_convention` lint). Used for types, variants, nominal constructors, `eff`, `sub`/modules, and type/mode/tail generic parameters |
| `ValueName` (`SnakeCase` / `UnderscoreName`) | Lowercase `_`-separated (`local_port`, `_unused`). Used for locals, parameters, `fn`, `meta fn`, fields, effect ops, static value parameters, and file path segments |
| `ScreamingSnakeCase` | Uppercase starting with `[A-Z]` and containing `_` or $\ge 2$ uppercase letters (`PI`, `UTF8`, `N_MAX`, `V1_0`). Reserved exclusively for `meta let` constants (`E0101` on `let`/other declarations; `E0103` in patterns) |
| `Wildcard` (`_`) | Discard binding/pattern only (`E0322` if read as an expression) |

- **Name resolution (`E0203`, `E0204`, `E0206`)**: Duplicate same-scope declarations fail `E0203`. Only inner-block local variable bindings (`let`/`var`, pattern binders, `recur` state binders, closure parameters) may shadow outer local variables (including function parameters); all other shadowing — module/`sub` top-level declarations or `use` imports shadowing Prelude bindings, `where` local declarations or block-local `use` shadowing outer/module/Prelude names, and local variables shadowing module declarations, imports, or Prelude bindings — fails `E0203`. `Type` and `Super` cannot be redeclared or shadowed (`E0203`). Unresolved names fail `E0204`. Sum variants live only in their defining sum's namespace (`Sum::Variant`) unless explicitly imported via `use` (at module or block scope); colliding imports fail `E0203` / `E0206`.

```ebnf
Identifier         ::= PascalCase | ValueName | ScreamingSnakeCase
ValueName          ::= SnakeCase | UnderscoreName
PascalCase         ::= [A-Z] { [0-9] }
                     | [A-Z] [a-z0-9]* [a-z] [a-z0-9]* { [A-Z] [a-z0-9]+ } [ [A-Z] ]
SnakeCase          ::= [a-z] { [a-z0-9] } { "_" [a-z0-9]+ }
ScreamingSnakeCase ::= [A-Z] { [0-9] } [A-Z] { [A-Z0-9] } { "_" [A-Z0-9]+ }
                     | [A-Z] { [A-Z0-9] } "_" [A-Z0-9]+ { "_" [A-Z0-9]+ }
UnderscoreName     ::= "_" [a-z] { [a-z0-9] } { "_" [a-z0-9]+ }
Wildcard           ::= "_"
PathSegment        ::= PascalCase [ GenericArgs ]
QualifiedName      ::= { "Super" "::" } { PathSegment "::" } Identifier
```

### Keywords

The following 26 reserved syntax keywords cannot be used as identifiers or field labels (`E0113`):

```text
as       ctl      defer    eff      else     fn       if
in       infer    let      match    meta     mut      new
pkg      pub      recur    ref      return   sub      type
use      var      via      where    with
```

- **Boolean Literal Tokens (`true`, `false`)**: Lexed as boolean literal tokens (`Kind::Bool`) rather than keywords; they remain reserved from identifier and field-label positions (`E0113`) and are valid as boolean literal singleton types (`true`, `false`).
- **Protected Names (`bool`, `int`, `f64`, `str`, `bytes`, `never`, `Type`, `Super`)**: Primitive type names cannot be used as identifiers or field labels (`E0113`), `Type` and `Super` cannot be redeclared or shadowed (`E0203`), and bare type names in runtime value expressions fail `E0319` (write `<int>`, `<never>`).
- **Contextual Identifiers (`linear`, `std`, `io`, `capture`, `up`)**: Ordinary `SnakeCase` identifiers in bindings, parameters, paths, and fields (`let linear = true`, `let io = 1`, `use std/io`). Recognized contextually only in `[linear] type`, `use std/...`, `@io`, `&capture`, and `&up` / `&up(...)`.

```ril
let linear = true                      -- OK: contextual outside 'linear type'
let io = 1                             -- OK: contextual outside '@io'
-- let ctl = 1                         -- Error [E0113]: reserved keyword
-- let defer = 1                       -- Error [E0113]: reserved keyword
-- let where = 1                       -- Error [E0113]: reserved keyword
-- let pkg = "core"                    -- Error [E0113]: reserved keyword
-- let via = 1                         -- Error [E0113]: reserved keyword
-- type BadField = .{ fn: bool }       -- Error [E0113]: reserved keyword as field label
-- let int = 0                         -- Error [E0113]: primitive type name
```

### Numeric Literals

Ril has two numeric types: arbitrary-precision signed `int` and IEEE-754 binary64 `f64`, with no width suffixes.

```ril
let big   = 1_000_000_000_000_000_000_000_000_000_000
let mask  = 0xFF_00
let ratio = 3.14159e-2

-- Rejected:
-- let bad_hex = 0x                    -- Error [E0111]: incomplete hex literal
-- let bad_suf = 42u8                  -- Error [E0111]: numeric suffixes are not supported
-- let bad_inf = 1.0e999               -- Error [E0326]: f64 literal overflows finite binary64
```

- Malformed digits, trailing `_`, or invalid suffixes fail `E0111`; `f64` overflow beyond finite binary64 fails `E0326`.
- Numeric literals lex uniformly as `IntLiteral` or `FloatLiteral`. In member-access position (after `.` or `?.`), plain decimal integer tokens (`0`, `1`) and two-part plain decimal floats (`0.1`, split into chained `.0` then `.1`, with `?.` applying only to the first step) parse as tuple indices; radix prefixes, `_` separators, and exponents are rejected with `E0120`.

```ebnf
IntLiteral     ::= DecimalLiteral | HexLiteral | OctalLiteral | BinaryLiteral
DecimalLiteral ::= Digit { [ "_" ] Digit }
HexLiteral     ::= "0" ( "x" | "X" ) HexDigit { [ "_" ] HexDigit }
OctalLiteral   ::= "0" ( "o" | "O" ) OctalDigit { [ "_" ] OctalDigit }
BinaryLiteral  ::= "0" ( "b" | "B" ) BinaryDigit { [ "_" ] BinaryDigit }
FloatLiteral   ::= DecimalLiteral "." DecimalLiteral [ Exponent ]
                 | DecimalLiteral Exponent
Exponent       ::= ( "e" | "E" ) [ "+" | "-" ] DecimalLiteral
Digit          ::= [0-9]
HexDigit       ::= [0-9a-fA-F]
OctalDigit     ::= [0-7]
BinaryDigit    ::= [0-1]
```

### Text and Byte Literals

`str` holds valid UTF-8 scalar sequences; `bytes` holds immutable byte sequences (`0..=255`).

```ril
let host      = "ril.dev"
let port      = 443
let url       = "https://{host}:{port}/v1"
let raw_path  = #"C:\data\ril"#
let raw_quote = ##"contains "# and {literal_braces}"##
let magic     = bytes"\x89PNG\r\n\x1a\n"
let http_line = bytes#"GET / HTTP/1.1"#
assert(url == "https://ril.dev:443/v1" && len(magic) == 8 && len(http_line) == 14)
```

```ril
-- Rejected text and byte literals:
-- let bad_unterm = #"unterminated"    -- Error [E0107]: requires closing '"#'
-- let bad_esc    = "\q"               -- Error [E0108]: unknown escape
-- let bad_uni    = "\u{D800}"         -- Error [E0109]: UTF-16 surrogate is not a Unicode scalar
-- let bad_byte   = bytes"λ"           -- Error [E0110]: non-ASCII byte literal character
-- let bad_raw_b  = bytes#"λ"#         -- Error [E0110]: non-ASCII raw byte literal character
-- let bad_interp = "val={}"           -- Error [E0112]: empty interpolation expression
```

- **Interpolation (`E0112`, `E0301`)**: `"{expr}"` inside `"..."` accepts `str`, `int`, `f64`, or `bool` (`E0301` otherwise; `E0112` on empty `{}` or malformed braces; `{{` and `}}` escape literal braces).
- **Strings (`E0107`–`E0109`)**: `"..."` is single-line (`E0107` on newline/EOF) with escapes `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, `\u{H+}` (1–6 hex digits; `E0109` on surrogates or `> 0x10FFFF`).
- **Character literals (`E0105`, `E0107`–`E0109`)**: `'...'` denotes a single Unicode scalar code point of type `int` (exact integer singleton constant, e.g., `'a' == 97`, `'\n' == 10`, `'λ' == 955`). Accepts one printable scalar or escape `\\`, `\'`, `\"`, `\n`, `\r`, `\t`, `\0`, `\u{H+}`. Empty `''`, multi-scalar `'ab'`, or unterminated `'a` fail `E0107`; unknown escapes fail `E0108`; invalid Unicode scalar escapes fail `E0109`; raw disallowed control characters fail `E0105`. Valid anywhere an integer literal is accepted (expressions, `match` patterns, ranges `'0'..='9'`, type literals, `meta`).
- **Raw strings (`E0107`)**: Open with $k \ge 1$ `#` tightly before `"` and close at the first `"` tightly followed by $k$ `#`; multiline (`CRLF -> LF`) with no escapes or interpolation.
- **Bytes (`E0110`)**: `bytes"..."` accepts single-line ASCII `0x20..0x7E` plus `\\`, `\"`, `\n`, `\r`, `\t`, `\0`, `\xHH` (2 hex digits). Raw `bytes#"..."#` admits multiline ASCII (`0x09`, `0x0A` with `CRLF -> LF`, `0x20..0x7E`) with no escapes.

```ebnf
StringLiteral     ::= '"' { StringCharacter | EscapeSequence | Interpolation } '"'
CharLiteral       ::= "'" ( CharCharacter | CharEscape ) "'"
RawStringLiteral  ::= "#" { "#" } '"' { RawCharacter } '"' "#" { "#" }
ByteStringLiteral ::= 'bytes"' { ByteCharacter | ByteEscape } '"'
                    | "bytes" RawByteLiteral
RawByteLiteral    ::= "#" { "#" } '"' { RawByteCharacter } '"' "#" { "#" }
Interpolation     ::= "{" Expression "}"
```

### Boolean and Unit Literals

```ebnf
Literal ::= IntLiteral | CharLiteral | FloatLiteral | StringLiteral | RawStringLiteral
          | ByteStringLiteral | "true" | "false" | "(" ")"
```

---

## Type System and Representation Visibility

Type expressions follow a strict six-level precedence hierarchy from lowest to highest: refinement (`|>`), union (`|`), prefix (`?`, array `[...]`), range (`..`, `..=`), postfix projection (`.`, `::_`), and atomic types (`PrimitiveType`, paths, value literals, records, maps, callables, parenthesized types or static expressions, and unquotes).

```ebnf
PrimitiveType         ::= "bool" | "int" | "f64" | "str" | "bytes" | "never"
TypeExpression        ::= TypeRefinement
TypeRefinement        ::= TypeUnion { "|>" RefinementPred }
RefinementPred        ::= QualifiedName [ GenericArgs ]
                        | "(" "\" ValueName "->" TypeStaticExpr ")"
                        | "(" TypeStaticExpr ")"
                        | TypeRange
TypeUnion             ::= TypePrefix { "|" TypePrefix }
TypePrefix            ::= "?" TypePrefix
                        | ArrayTypePrefix TypePrefix
                        | TypeRange
TypeRange             ::= TypePostfix [ ".." [ RangeBound ] | "..=" RangeBound ]
                        | ( ".." | "..=" ) RangeBound
RangeBound            ::= TypePostfix
TypePostfix           ::= TypeAtom { "." ( FieldLabel | PascalCase | TupleIndex | "(" Expression ")" ) | "::_" }
TypeAtom              ::= PrimitiveType
                        | TypeReference
                        | ValueLiteralType
                        | ResultType
                        | TypeValueType
                        | MapType
                        | RecordType
                        | MappedRecordType
                        | CallableType
                        | TypeFnType
                        | ParenTypeOrStaticExpr
                        | "<" Expression ">"
ValueLiteralType      ::= [ "-" ] IntLiteral
                        | CharLiteral | StringLiteral | RawStringLiteral | ByteStringLiteral
                        | "true" | "false"
ParenTypeOrStaticExpr ::= TupleType
                        | "(" TypeStaticExpr ")"
                        | "(" TypeExpression ")"
TypeStaticExpr        ::= StaticLogicalOr
StaticLogicalOr       ::= StaticLogicalAnd { "||" StaticLogicalAnd }
StaticLogicalAnd      ::= StaticComparison { "&&" StaticComparison }
StaticComparison      ::= StaticBitXor [ RelOperator StaticBitXor ]
StaticBitXor          ::= StaticBitAnd { "^" StaticBitAnd }
StaticBitAnd          ::= StaticShift { "&" StaticShift }
StaticShift           ::= StaticAdd { ( "<<" | ">>" ) StaticAdd }
StaticAdd             ::= StaticMul { ( "+" | "-" ) StaticMul }
StaticMul             ::= StaticUnary { ( "*" | "/" | "%" ) StaticUnary }
StaticUnary           ::= ( "-" | "!" | "~" ) StaticUnary | StaticPostfix
StaticPostfix         ::= StaticPrimary { "(" [ ArgumentList ] ")" | "[" Expression "]" | "." ( FieldLabel | TupleIndex ) | "::_" }
StaticPrimary         ::= Literal | QualifiedName [ GenericArgs ] | "(" TypeStaticExpr ")"
ResultType            ::= "!<" TypeExpression "," TypeExpression [ "," ] ">"
TypeFnType            ::= "type" "(" [ TypeExpression { "," TypeExpression } [ "," ] ] ")" "->" TypeExpression
TypeReference         ::= QualifiedName [ GenericArgs ]
```

### Value Types

`bool`, `int`, `f64`, `str`, `bytes`, `()`, `never`, unit nominal types (`type Marker`), and nominal types wrapping a value type (e.g., `type UserId(int)`, `type Report(sub str)`) copy by value and have no object identity.

```ril
let a = "hello"
let b = a                              -- Value copy
-- let ref bad_ref = a                 -- Error [E0402]: value type 'str' forbids 'ref'
-- fn bad_param(mut n: int) -> () {}   -- Error [E0401]: value type 'int' forbids 'mut' parameter
```

Value types forbid `ref`, `mut`, `^mut`, `new`, `via`, `clone`, and `derive` (`E0402` in bindings/fields/elements/expressions; `E0401`/`E0411` in parameters/call markers; `E0546` on `-> new`; `E0550` on `via`; `E0301` on `clone`; `E0536` on `derive`).

### Shared Object Types

Records (`.{...}`), nonempty tuples `(A, B)`, arrays `[M]T`, maps `[K: M V]`, `Set<T>`, sums, and nominal types wrapping a shared object have automatically reclaimed object identity. Immutable bindings (`let`) alias deeply immutable snapshots freely; shared write access requires explicit `^mut`.

### Record Types and Open Record Tails

Record types, values, patterns, and mapped types uniformly use `.{...}`. Record fields may carry orthogonal `Slot` (`var`) and `Access` (`mut`, `^mut`, `ref`) modifiers (`var`, `mut`, `^mut`, `ref`, `var mut`, `var ^mut`, `var ref`), inferred `via` modes, or static `Slot`/`Access` expressions (`S A`, `S`, `A`, `E0356`).

```ril
type WithId<R> = .{ id: int, ..R }
type ServerCfg(.{ host: str, port |> Between<1, 65535> = 8080, var retries |> Nat = 3, slot |> 0..16 = 0 })

fn get_id(item: .{ id: int, .. }) -> int { item.id }

let cfg = ServerCfg::(.{ host: "ril.dev" })
assert(get_id(.{ id: 7, active: true }) == 7)
assert(cfg.port == 8080 && cfg.retries == 3 && cfg.slot == 0)
assert(get_id(cfg::_ |> \_ -> .{ id: 1 }) == 1)
```

```ril
-- Rejected field, tail, and default cases:
-- type BadDup = .{ id: int, id: int }                  -- Error [E0210]: duplicate field label
-- type BadOverlap = WithId<.{ id: str }>               -- Error [E0212]: tail overlaps 'id'
-- type BadTail = WithId<int>                           -- Error [E0306]: tail requires structural record
-- let bad_extra: .{ id: int } = .{ id: 1, x: 2 }       -- Error [E0302]: unexpected field 'x'
-- let bad_miss: .{ host: str, port: int } = .{ host: "a" } -- Error [E0307]: missing field 'port'
-- let bad_unknown = cfg.email                          -- Error [E0336]: unknown field 'email'
-- let bad_dyn = cfg["host"]                            -- Error [E0324]: dynamic bracket index on record
-- let bad_mode: .{ var x: int } = .{ x: 1 }            -- Error [E0357]: incompatible member mode

-- type BadAliasDef = .{ port: int = 8080 }              -- Error [E0359]: alias forbids field defaults
-- type BadNested(.{ inner: .{ x: int = 1 } })           -- Error [E0359]: default only on root fields
-- type BadMutDef(.{ mut items: []int = [] })            -- Error [E0404]: writable field forbids default
-- type BadFwd(.{ a: int = b, b: int = 1 })              -- Error [E0408]: forward field reference
-- eff Rng { fn next() -> int }
-- type BadImpure(.{ seed: int = Rng::next() })          -- Error [E0409]: field default must be pure
```

- **Closed records**: Exact field set, order irrelevant (`E0210` duplicate, `E0307` missing, `E0302` unexpected, `E0336` unknown field read, `E0324` dynamic `rec[k]`).
- **Open record tails (`..R` / `..`)**: Opens structural records (row polymorphism) in generic constraints, aliases, or direct callable parameters (`E0306` on non-record/nominal—unwrap via `::_`; `E0212` on label overlap; `E0357` on mode mismatch). Anonymous `..` is permitted only in generic constraints and direct callable parameters (and transparent aliases expanded there); concrete storage and return types require closed records or explicit generic tail parameters (`E0344`).
- **Root field visibility & defaults (`sub` / `pkg`, `= expr`)**:
  - Field defaults (`= expr`) are allowed only on root fields of `NominalTypeDecl` records (`E0359` on aliases, nested/anonymous/parameter/sum records). Root fields of transparent nominal records also admit `meta(...)` attributes and leading `sub`/`pkg` representation visibility modifiers (`sub` seals the field outside the exact defining file or `sub`; `pkg` seals it outside the defining package; omitted is transparent; placing `pub`, misordering `sub`/`pkg` after `var`/access mode, or placing `sub`/`pkg` on non-root or sealed-payload record fields fails `E0120`).
  - Defaults are allowed only on plain or `var` fields—forbids `mut`/`^mut`/`ref`/`via` and parametric `StorageModeExpression` (`E0404`), self/forward references (`E0408`), and impure expressions (`E0409`).
  - At construction (`ServerCfg::(.{ host: "ril.dev" })`), explicit fields evaluate left-to-right first, then omitted defaults in declaration order.

- **Field refinements (`|>`)**: Record fields may omit `: BaseType` when a leading `|> Pred` uniquely determines the concrete base type (`.{ port |> Between<1, 65535> = 8080, retries |> Nat = 3, slot |> 0..16 = 0 }`).

```ebnf
RecordType      ::= ".{" [ RecordFieldList ] "}"
RecordFieldList ::= RecordTail
                  | RecordField { "," RecordField } [ "," RecordTail ] [ "," ]
RecordField     ::= { MetaAttr } [ RepVisibility ] [ RecordFieldMode ] FieldLabel ( ":" TypeExpression | StaticProof { StaticProof } ) [ "=" Expression ]
RepVisibility   ::= "sub" | "pkg"
RecordFieldMode ::= MemberMode | "via" | [ StorageModeExpression ] StorageModeExpression | "var" StorageModeExpression | StorageModeExpression ( "mut" | "^mut" | "ref" )
FieldLabel      ::= ValueName
RecordTail      ::= ".." [ PascalCase ]
MemberMode      ::= "var" [ "mut" | "^mut" | "ref" ]
                  | "mut" | "^mut" | "ref"
```

### Array, Map, Set, and Tuple Types

Arrays `[M]T` / `[n]T` / `[M; n]T`, maps `[K: M V]`, and `Set<T>` are shared-object collections with automatically reclaimed identity; tuples `()` and `(A, B, ...)` are fixed-arity immutable aggregates.

```ril
let xs: [3]int = [10, 20, 30]
let mut table: [str: int] = ["ok": 200]
table["not_found"] = 404
let pair: (int, str) = (1, "one")
assert(xs[0] == 10 && table?["ok"] == Some(200) && pair.1 == "one")

-- Rejected:
-- let bad_map_read = table["missing"] -- Error [E0362]: map key not statically proved present; use 'table?["missing"]' or guard 'if in("missing", table)'
-- let bad_idx = pair.2                -- Error [E0312]: tuple index out of bounds
-- type BadKey = [f64: int]            -- Error [E0328]: 'f64' cannot be a map/set key
-- type BadElem = [var][]int           -- Error [E0356]: element mode forbids 'var'
```

- **Element modes & lengths (`E0356`, `E0323`, `E0815`)**: Unmarked `[]T` / `[K: V]` hold deeply immutable elements. Element modes admit `mut`, `^mut`, `ref`, `via`, or a static `Access` expression (`E0356`; `var` / `Slot` is forbidden on collection elements). Arrays also admit first-class length specifications (`[n]T`, `[mut; n]T`, `[1..]T`, `[..=n]T`, `[Nat]T`), requiring non-negative length bounds (`E0815` negative constant, `E0323` unproved non-negative; `[..hi]T` implies lower bound `0` and requires `hi >= 0`; exclusive `mut []T` whose length is proved equal to `n` may pass directly to fixed-length `mut [n]T` as detailed in [Dependent, Range, Sized-Array, and Literal Types](#dependent-range-sized-array-and-literal-types)). Must-consume linear values (`ctl(...)` continuations, user-defined `linear type`s, and composites transitively containing them) live in plain mode-free containers (`[]L`, `[K: L]`, `.{ f: L }`, or sums) with destructive extraction (`match`, `let`, `recur` with `Array::pop`, `Array::pop_front`, `Array::remove`, `Map::replace`, `Map::remove`, `Map::pop_entry`) while forbidding `var` (`E0532`), member access modes (`E0356`), non-destructive indexing (`xs[i]`, `m?[k]`, `E0548`), `Array::clear`/`Map::clear` and `Map::insert` overwrite (`E0625`), `Set<T>`, and map keys (`E0328`). User-defined linear collections additionally support linear-safe `in(k, m)` / `Map::keys` and scoped `ref`/`mut` access inside `recur` loops.
- **Keys, indexing & order (`E0328`, `E0362`)**: Map keys `K` and `Set<T>` elements require structural equality (`E0328`). Direct map reads `m[k]` and compound assignments `m[k] += v` require static key membership (`k |> In<m>`, `if in(k, m)`, `if m?[k] != None`, `m[k] = v`, or `In<k, m>`; `E0362` otherwise); safe lookup `m?[k] -> ?V` requires no proof; `m[k] = v` inserts/updates. Lengths and indices have type `int`. `Map::entries`, `Map::keys`, `Map::values`, `Map::each`, `Set::to_array`, and `String::repr` over maps and sets follow deterministic insertion order (updating an existing key preserves position; removing and reinserting appends at the end).
- **Tuples (`E0312`)**: Zero-element `()` or $\ge 2$ elements `(A, B)`. `(T)` is grouping. Tuple slots are immutable.

```ebnf
ArrayTypePrefix       ::= "[" "]"
                        | "[" ElementAccessMode "]"
                        | "[" ElementAccessMode ";" ArrayLenSpec "]"
                        | "[" ArrayLenSpec "]"
ArrayLenSpec          ::= TypeRange | TypeStaticExpr
ElementAccessMode     ::= "mut" | "^mut" | "ref" | "via" | StorageModeExpression
StorageModeExpression ::= { "Super" "::" } { PathSegment "::" } ( PascalCase | ScreamingSnakeCase )
MapType               ::= "[" TypeExpression ":" [ ElementAccessMode ] TypeExpression "]"
TupleType             ::= "(" ")"
                        | "(" TypeExpression "," TypeExpression { "," TypeExpression } [ "," ] ")"
```

### Sum Types and Variant Spreading

Each sum variant declares either a unit tag or **one** payload type (multiple items inside `(...)` form a tuple payload; empty `()` is unit payload `()`).

```ril
pub type Shape {
    Origin
    Circle(f64)
    Rect(f64, f64)
    Polygon(.{ vertices: [](f64, f64), closed: bool })
}

let s1 = Shape::Origin
let s2 = Shape::Circle(5.0)
let s3 = Shape::Rect(10.0, 20.0)
let s4 = Shape::Polygon(.{ vertices: [(0.0, 0.0)], closed: true })
let s5 = Shape::Rect((3.0, 4.0))       -- Single tuple matches Rect(f64, f64)
let opt: ?int = 99 |> Some
let res: !<int, str> = 42 |> Ok
assert(opt == Some(99) && res == Ok(42))

-- Rejected:
-- let _ = Shape::Origin()             -- Error [E0338]: unit variant takes no payload
-- type BadSingleRes = !<int>          -- Error [E0120]: '!<T, E>' requires both Ok and Err types
```

- **Scoping, construction & sugars**: Sum variants are default-qualified (`Shape::Origin`, `Shape::Circle(5.0)`), residing only in their defining sum's namespace unless explicitly imported via `use` (module- or block-level; prelude exports `Some`, `None`, `Ok`, and `Err`). Unit variants stand alone (`None`, `Shape::Origin`; `Shape::Origin()` fails `E0338`). Payload variants use tight `(...)` (`Ok(42)`, `Ok()`, `Shape::Rect(10.0, 20.0)`; `Some::(42)` fails `E0338`, named labels fail `E0339`, `mut` args fail `E0406`), and bare payload-variant names act as first-class callables `fn(Payload) -> Sum` (`42 |> Ok`, `5.0 |> Shape::Circle`). `?T` ≡ `Option<T>`; `!<T, E>` ≡ `Result<T, E>`.
- **Payload modes**: Single-payload constructors (`Some(ref x)`, `Some(^mut x)`) restrict the outer sum's authority to the payload's mode (`E0522`/`E0510` on unshared `mut`/`[mut]Sum`). Multi-arg tuple payloads (`Pair(a, b)`) have immutable slots (`E0535` on `ref`/`^mut`).

```ebnf
SumTypeDecl        ::= ( TypeDeclHead | LinearTypeHead ) [ RepVisibility ] "{" [ VariantDeclList ] "}"
VariantDeclList    ::= VariantDeclItem { Separator VariantDeclItem } [ Separator ]
VariantDeclItem    ::= VariantSpread | VariantDecl
VariantSpread      ::= ".." TypeReference
VariantDecl        ::= { MetaAttr } PascalCase [ "(" [ VariantPayloadType ] ")" ]
VariantPayloadType ::= TypeExpression { "," TypeExpression } [ "," ]
```

#### Sum Variant Spreading and Subset Conversion

`..SubType` splices another accessible transparent sum's variants into a superset sum, establishing static sum inclusion $Sub \preceq_{\text{sum}} Sup$ when `Sup` is transparent (or inside a `sub`/`pkg`-sealed sum's transparent scope; sealed outside with `E0308` / `E0301`).

```ril
pub type DbErr   { Deadlock; ConnLost(str) }
pub type AuthErr { MissingToken; Expired }
pub type ApiErr  { ..DbErr; ..AuthErr; BadInput(str) }
-- type ConflictErr { ..DbErr; ConnLost(int) } -- Error [E0213]: conflicting payload for 'ConnLost'

fn handle_err(err: ApiErr) -> new (int, str) {
    match err {
        DbErr as db              -> (503, match db { DbErr::Deadlock -> "retry"; DbErr::ConnLost(h) -> h })
        AuthErr                  -> (401, "unauthorized")
        ApiErr::BadInput(field)  -> (400, field)
    }
}

fn widen_demo(e: DbErr) -> ApiErr { e as ApiErr } -- OK: DbErr <= ApiErr
```

- **Spread checks**: Fails `E0306` on non-sum, `E0308` on sealed/open sum, `E0313` on cycles, and `E0213` on conflicting payload shapes for the same tag (including unit `Ping` vs unit-payload `Ping()`); identical tags with equivalent payloads deduplicate cleanly.
- **Three inclusion operations** (when $Sub \preceq_{\text{sum}} Sup$):
  1. **Postfix `?` widening**: `sub_res?` widens `Err(sub_err)` to `Sup` in a function returning `!<T, Sup>`.
  2. **Explicit widening (`e as Sup`)**: Re-wraps `Sub` into `Sup` (`E0301` otherwise).
  3. **Pattern subset matching (`Sub as binder`, `Sub`)**: Matches any variant belonging to `Sub` (with or without re-wrapping into `binder`).

| Source authority of `e` | Subset re-wrap (`Sub as x` / `e as Sup`) provenance rule |
| :--- | :--- |
| Deeply immutable `e` (or immutable-only payloads) | Produces an ordinary deeply immutable value |
| `new`-qualified | Preserves unbound `new` qualification on the target sum |
| Shared writable `^mut` (with mutable payload members) | Requires `^mut` marker (`Sub as ^mut x` / `(^mut e) as Sup`, `E0510`); returning records `&return(^mut src)` |
| `ref` / `mut` access (with live/mutable payload members) | Scoped access bounded by source's valid scope; forbids persistent `let ref` (`E0543`) and root `-> ref(src)` (`E0545`); contained return records `&return(ref src)` |

### Nominal Types, Type Aliases, and Representation Visibility

Ril defines three data type declaration forms (`type A = ...`, `type A(...)`, `type A { ... }`) plus orthogonal `sub` / `pkg` representation visibility and contextual `linear`:

```ril
pub type Disconnected
pub type Connected
pub type UserId(int)
pub type OrgId(int)
pub type Point(int, int)
pub type Port(1..=65535)
pub type Conn<State>(sub .{ fd: int })
pub type BoundedCursor(.{ data: bytes, sub var pos: int = 0 }) |> (0 <= pos && pos <= Len<data>)

pub fn open_raw() -> new Conn<Disconnected> { Conn::(.{ fd: -1 }) }
pub fn dial(new c: Conn<Disconnected>, fd: int) -> new Conn<Connected> {
    Conn::(.{ fd: c.fd + fd + 1 })
}
pub fn close_conn(new _c: Conn<Connected>) -> () {}
pub fn port_div(n: int, p: Port) -> int { n / p::_ } -- Proved non-zero by 'Port' invariant
pub fn step_cursor(mut c: BoundedCursor) -> () {
    if c.pos < len(c.data) { c.pos += 1 }
}

let uid = UserId::(42)
let pt = Point::(3, 4)
let port = Port::(8080)
assert(uid::_ == 42 && pt::_ == (3, 4) && Disconnected::_ == () && port_div(16160, port) == 2)
close_conn(dial(open_raw(), 3))
```

```ril
-- Rejected nominal, alias, and representation-visibility cases:
-- let bad_nom: OrgId = UserId::(1)    -- Error [E0305]: distinct nominal types
-- let _ = UserId(42)                  -- Error [E0338]: nominal wrapping requires '::(...)'
-- let _ = 42 |> UserId::()            -- Error [E0338]: nominal wrap is not a direct pipeline target
-- let _ = UserId                      -- Error [E0319]: payload nominal type is not a value; use '\x -> UserId::(x)'
-- let _ = Disconnected::()            -- Error [E0338]: unit nominal stands alone without '::()'
-- type Empty()                        -- Error [E0120]: use 'type Empty' for unit nominal or 'type Unit(())' for unit payload
-- type BadMode(mut []int)             -- Error [E0356]: single-element nominal/parenthesized type forbids member modes
-- type BadInv(.{ var n: int }) |> (n > 0) -- Error [E0356]: mutable invariant fields must be 'sub'-sealed
-- let _ = Port::(0)                   -- Error [E0323]: fails 'Port' static invariant '1..=65535'
-- let _ = Conn.{ fd: 1 }              -- Error [E0338]: nominal record uses 'Conn::(.{ ... })', not 'Conn.{ ... }'
-- type Cyc = Cyc                      -- Error [E0313]: cyclic transparent type alias
-- type BadWrap(BadWrap)               -- Error [E0313]: cyclic nominal wrapper
-- let bad_peek = c1.fd                -- Error [E0308]: 'sub'-sealed representation inaccessible outside defining scope
```

| Form | Syntax | Identity & representation |
| :--- | :--- | :--- |
| Type alias | `type Point = .{ x: f64, y: f64 }`<br>`type Method = "GET" \| "POST"`<br>`type Orderable = int \| f64 \| str \| bytes` | Transparently equivalent to target (`E0313` cycles; forbids `meta(...)` `E0708` and defaults `E0359`). Record aliases construct via `Point.{ x: 1.0, y: 2.0 }` and destructure via `.{ x, y }`. Homogeneous value literal unions (`"GET" \| "POST"`, `200 \| 404`) and range/refinement aliases (`type Nat = 0..`) are first-class runtime types. Heterogeneous closed type sets (`int \| f64 \| str \| bytes`) name compile-time generic domains usable only in generic bounds, quoted `<A \| B>` type values, and `meta match` patterns (`E0318` in storage, parameter, return, or compound-type positions) |
| Nominal type & representation visibility | `type Marker`<br>`type UserId(int)`<br>`type Token(sub str)`<br>`type Conn(pkg .{ fd: int })`<br>`type Port(1..=65535)`<br>`type Cursor(.{ data: bytes, sub var pos: int = 0 }) \|> (0 <= pos && pos <= Len<data>)` | Compile-time erased distinct type (`E0305` distinct identity; `E0313` direct cycles); inherits value vs. `SharedObject` and must-consume status across interfaces. Unit nominals stand alone (`Marker::()` fails `E0338`); payload nominals wrap and destructure via tight `::(...)` (`UserId::(42)`, `Point::(1, 2)`, `Req::(.{ k: "a" })`, `let UserId::(n) = u`; bare payload nominal in value position fails `E0319`). Postfix `::_` unwraps values/places (`w::_`, `Marker::_`, `d::_.0 = 9`, `mut bag::_`) and types (`UserId::_`, `Box<T>::_`, `Derived<W>::_` -> `Derived<W::_>`) as the mode- and provenance-preserving inverse of `Name::(...)` (`E0308` on sealed representation, `E0301` on non-nominals, `E0510` on binding a second unshared `let mut` alias). **Unified `sub`/`pkg` visibility**: optional `sub` seals the payload/field/sum outside its exact defining file or `sub` (`E0308`); optional `pkg` keeps it transparent across the defining package (`E0910` requires `pkg`-accessible representation) and sealed outside (`E0308`); omitted is transparent everywhere. **Tier 1 (per-field)** operations (`x.f`, `T.f`, partial `Name::(.{ f, .. })`) require only the payload and accessed field `f` to be visible (`sub`-sealed fields stay hidden while public fields like `c.data` remain readable). **Tier 2 (full representation)** operations (`Name::(...)`, `x::_`, `T::_`, `derive`, `Meta::fields`, `<Name::(let Inner)>`, `==`/`!=` on sealed records) require full accessibility of the payload and every root field (`E0308`). **Static invariants**: refinement payloads (`type Port(1..=65535)`) and trailing `\|> Pred` invariants on non-linear payload nominals are verified at every `Name::(...)` construction (`E0323`), auto-seed into the prover on use, support inline-closure `derive` with exit re-verification (`E0323`; mid-closure draft coercion fails `E0536`), and remain bidirectional across `.rili` when transparent (`E0552`). Mutable invariants are permitted iff the payload is a `SharedObject` containing no `ref` or `^mut` members recursively at any depth, and either the whole payload is `sub`-sealed or every `var`/live/`SharedObject` root record field is `sub`-sealed (`E0356` otherwise; outer `^mut` sharing is forbidden). Mutating a field unpacks the binding locally and requires re-establishing the invariant (`E0323`, Pack/Unpack) before passing the whole object to any call, before any non-leaf potentially re-entrant/unwinding call, before `defer` / branch joins / `recur(...)` jumps, or at function exit. Bodyless sealed declarations `type Name<...>(sub)` are reserved for compiler-backed stdlib nominal handles such as `Derived<T>` (`(pkg)` and trailing `|>` fail `E0120`). |
| Linear type | `linear type Ticket(int)`<br>`linear type File(sub .{ fd: int, var pos: int })` | Contextual `linear` modifier (`[Visibility] ["linear"] "type"`; forbids `=` aliases, `E0120`) marks nominal wrappers, unit nominals, and sums as **must-consume** (`E0625` if unconsumed, `E0549` on double/post-consume use); wrapping a must-consume payload behind `sub`/`pkg` visibility requires `linear type` (`E0625`). Admits pinned `let`/`let mut` bindings, call-scoped `ref`/`mut` parameters (including value-backed `linear type Fd(sub int)`), 1:1 `recur` state threading, and plain root consumption; forbids `var` (`E0532`), `^mut` (`E0401`/`E0510`), `let ref` (`E0402`), `new` (`E0411`/`E0546`), `via` (`E0550`), member modes (`E0356`), `clone` (`E0301`), `derive` (`E0536`), `==`/`!=` (`E0327`), map/set keys (`E0328`), closure/`&up` capture (`E0625`), and `meta` export (`E0816`). Direct linear returns omit `-> new` (`-> File`); `SharedObject` wrappers over linear types keep `-> new` (`-> new !<File, IoErr>`). Phantom type parameters on sums (`type Marker<T> { Unit }`) do not confer must-consume status unless referenced by a variant payload |
| Sum type | `type Res<T, E> { Ok(T); Err(E) }`<br>`type Secret sub { A; B(int) }` | Closed variant type (optional `sub`/`pkg` before `{` seals construction, widening, spreading, and matching outside the defining scope or package, `E0308`; `linear` marks every variant must-consume) |

```ebnf
TypeDecl           ::= TypeDeclHead "=" ( TypeSetKind | TypeExpression | TypeFunctionExpr )
NominalTypeDecl    ::= ( TypeDeclHead | LinearTypeHead ) [ "(" ( "sub" | [ RepVisibility ] NominalPayloadType ) ")" { StaticProof } ]
NominalPayloadType ::= TypeExpression { "," TypeExpression } [ "," ]
TypeDeclHead       ::= { MetaAttr } [ Visibility ] "type" PascalCase [ GenericParams ]
LinearTypeHead     ::= { MetaAttr } [ Visibility ] "linear" "type" PascalCase [ GenericParams ]
LocalTypeDecl      ::= TypeDecl | NominalTypeDecl | SumTypeDecl
```

### Dependent, Range, Sized-Array, and Literal Types

All first-class refinement, range, sized-array, literal-union, and value-singleton types normalize to an erased refinement `Ref(Base, v. pred(v))` with zero runtime layout overhead:

```ril
pub type Method = "GET" | "POST" | "PUT" | "DELETE"
pub type ValidSlice = \n |> Nat, lo: int, hi: int -> 0 <= lo && lo <= hi && hi <= n

-- Singleton bool returns narrow caller 'if'/'match' branches automatically:
pub fn is_port(n: int) -> (1 <= n && n <= 65535) {
    1 <= n && n <= 65535
}
pub fn can_slice(xs: [n]int, lo: int, hi: int) -> ValidSlice<n, lo, hi> {
    0 <= lo && lo <= hi && hi <= len(xs)
}

-- Auto-implicit 0-quantity indices 'm', 'k', 'n' link dimensions without boilerplate:
pub fn dot(a: [n]int, b: [n]int) -> int {
    recur 0..len(a) as i..end, 0 as acc {
        if i < end {
            recur((i + 1)..end, acc + a[i] * b[i]) -- 'b[i]' proved in-bounds via shared 'n'
        } else {
            acc
        }
    }
}

fn parse_port(raw: int) -> 1..=65535 {
    if is_port(raw) { raw } else { 8080 }
}

fn demo_dependent(raw: int, m: [str: int], key: str) -> int {
    let port |> 1..=65535 = parse_port(raw)
    let hit = if in(key, m) { m[key] } else { 0 }
    dot([1, 2, 3], [4, 5, 6]) + port + hit
}
assert(demo_dependent(443, ["k": 10], "k") == 485)
```

```ril
-- Rejected dependent, literal, stability, invariance, and 0-quantity index forms:
-- type BadFloat = 1.0 | 2.0                          -- Error [E0318]: f64 literal cannot be a singleton type
-- let bad_hetero: int | str = 1                      -- Error [E0318]: heterogeneous union is not a runtime type
-- fn bad_unsat(x |> 5..2) -> int { x }               -- Error [E0311]: globally unsatisfiable precondition
-- fn bad_idx_only(x |> 0..n, y |> 0..n) -> int { x + y } -- Error [E0344]: implicit index 'n' lacks determining parameter
-- fn bad_erased(a: [n]int) -> int { n }              -- Error [E0817]: erased 0-quantity index 'n' in runtime expression
-- fn bad_mut_ret(mut xs: []int) -> 0..Len<xs> { 0 }  -- Error [E0363]: non-Stable 'mut' path in bare return type
-- fn bad_mut_inv(mut xs: [3]int) -> () { let ^mut ys: []int = xs; Array::push(mut ys, 4) } -- Error [E0306]: mutable slot is invariant
```

1. **Inline Refinement Types, Refinement Lambdas & Type-Level Pipelines (`A |> P`, `A |> F`, `A |> (expr)`, `A |> (\x -> expr)`)**: `|>` threads a type left-to-right just like value pipelines. When the RHS is a type-returning `type` function `F` (or `F<Args...>`), `A |> F` applies `F<A>` (and `A |> F<Args...>` applies `F<A, Args...>`, chaining as `T |> WrapA |> WrapB`). When the RHS is a `bool`-returning `type` function `P`, parenthesized static boolean expression `(expr)`, or refinement lambda `(\x -> expr)` binding the subject value `x`, it refines `A` (`Ref(Erase(A), x. pred_A(x) && P(x))`; also applies to static type kinds `Type |> Meta::RecordTarget`). Refinement lambdas lower to self-contained, `.rili`-serializable predicates usable across module boundaries. Applying a type transformer after a value refinement requires grouping parentheses (`(int |> NonZero) |> Wrap`).
2. **Range Types (`a..b`, `a..=b`, `a..`, `..b`, `..=b`)**: First-class integer and finite `f64` interval types (`0..n`, `0.0..=1.0`; `std/core` exports `Nat = 0..` and `Positive = 1..`, and `f64` range types imply `Finite`). Bare `..` fails `E0120`; `..` does not scan across a newline for an upper bound; `..=` requires an upper bound; `meta let` constants are valid range bounds. Symbolic empty ranges (e.g., `lo..hi` on a branch where `lo == hi`) are well-formed and do not subtype unrelated base types (`5..2 <: int`, `5..2 </: str`). A function whose entry assumptions are globally `unsat` fails `E0311`; containers over empty element types (`[](5..2)`, `?(5..2)`) remain satisfiable (implying `Len == 0` / `None`).
3. **Sized and Range-Length Array Types (`[n]T`, `[mut; n]T`, `[1..]T`, `[..=n]T`, `[Nat]T`)**: `[e]T` requires `e >= 0` (`E0815` negative constant, `E0323` unproved); `[lo..hi]T` requires `lo >= 0`; `[..hi]T` implies lower bound `0` with `hi >= 0`. `[n]T` allows length-preserving `mut`/`^mut`/`ref` writes (`xs[i] = v`, `Array::swap`) and rejects resizing (`Array::push`/`pop`); exclusive `mut []T` whose length is proved equal to `n` may pass into a fixed-length `mut [n]T` parameter (strictly `mut`, never `^mut`, preserving `Len` across the call while invalidating element values; reverse `mut [n]T -> mut []T` remains `E0306`), and exclusive `mut []T` supports flow-sensitive strong length updates and exiting-scope `new` promotion into `new [n]T`.
4. **Sigma Dependent Records & Container Element Refinements (`All<xs, P>`)**:
   - **Sigma dependent records**: Record fields may reference strictly earlier immutable (`!var`, plain) fields in trailing refinements (`type Slice<T> = .{ data: []T, lo |> 0..=Len<data>, hi |> lo..=Len<data> }`). Referenced prior fields forbid `var`/`mut`/`^mut`/`ref` storage (`E0363`) and are deeply frozen against in-place mutation even through an outer `let mut` binding (`E0406`). Trailing unreferenced `var` fields remain mutable with refinement re-verification on assignment, rvalue projections strip self-relative refinements, and `derive` requires an inline closure (`E0536`) with exit re-verification (`E0323`).
   - **Container element refinements (`All<xs, P>`)**: `std/core::All<xs, P>` asserts that every element of `xs` satisfies `P` (backed by quantified `ForallFact` tracking across indexing, `push`, `xs[i] = v`, and permutation operations `swap`/`reverse`/`sort`/`sort_by`). Non-writable container views (`let`/`ref` over non-writable elements) permit covariant element refinement weakening (`[](0..n) <: []int`, `[]Byte <: []int`), while mutable containers (`mut`/`^mut`) enforce recursive element refinement invariance (`E0306`).
5. **Homogeneous Value Literal Types, Literal Unions, and Singletons**: Value literal types (`42`, `-1`, `"GET"`, `bytes"OK"`, `true`) and homogeneous value literal unions (`"GET" | "POST"`, `200 | 404`) are restricted to `int`, `bool`, `str`, and `bytes` (`f64` literals and heterogeneous unions fail `E0318`). Homogeneous literal unions are zero-overhead runtime types that participate in `match` exhaustiveness. Synthesis widens literals (`let x = 1` synthesizes `int` while DBM retains `x == 1`); bidirectional checking narrows directly to expected literal/range/sized types. Any erased `int`/`bool`/`str`/`bytes` expression `e` in type position denotes the singleton type `Ref(B, v. v == e)`; singleton `bool` return types (`-> In<k, m>`, `-> (1 <= n && n <= 65535)`) automatically inject `pred` in the `true` branch and `!pred` in the `false` branch at call sites.
6. **Auto-Implicit `0`-Quantity Index Parameters (`E0344`, `E0817`)**: An undeclared `ValueName` identifier `n` in a function, `eff` op, or `CallableType` signature generalizes implicitly to an erased `0`-quantity `Nat` index when all four conditions hold:
   - it does not shadow any outer visible value (`E0203`; `PascalCase` type parameters never auto-generalize);
   - it stays local to its own signature (inner `CallableType` indices do not hoist outward);
   - it occurs at least twice across parameter types, return type, and signature `where`; and
   - it appears at least once in a determining parameter position (`[n]T`, `[n + c]T`, singleton parameter `x: n`, or an exact top-level equality witness `proj(p) == n + c` / `Len<proj(p)> == n + c` along an immutable stable path inside a refined type such as a symbolic type function `Matrix<m, k>`; inequality-only predicates such as `0 <= x && x < n` fail `E0344`).
   Inside bodies, an erased `0`-quantity index may appear only in erased positions (type annotations, local `where`, static `type`-function arguments; referencing it in a closure type adds no `&up`/`&capture`). Evaluating an erased index in a runtime expression or runtime refinement pattern fails `E0817` (bridge through a runtime `Stable` value such as `let n_rt = len(a)`).
7. **Path Stability (`Stable(p)`, `E0363`), Mutable Invariance (`E0306`), Snapshots, and Closures**:
   - **Path stability (`E0363`)**: Path `p = x.f...` is `Stable(p)` iff its root `x` is a non-reassignable value copy, deeply immutable `let` snapshot, `recur` state binding, constant, or `0`-quantity index (never `var`, `mut`, `^mut`, or `ref`). Every persistent dependent type (local annotations, `var`, record fields, collection elements, nominal invariants, `CallableType`, `ctl(...)`) requires `Stable` paths (`E0363`).
   - **Mutable invariance (`E0306`)**: All writable/reassignable slots (`mut`/`^mut` bindings and parameters, `var`/`mut`/`^mut` fields, `[mut]T`/`[^mut]T` elements) are strictly invariant in refinements, lengths, and literals (`E0306` on weakening or narrowing across mutable boundaries); only plain `let` and read-only `ref` permit covariant refinement weakening (`[n]T <: []T`).
   - **Return stability & `ref` call snapshots**: `mut`/`^mut` parameters cannot appear bare in return types (`E0363`; express post-state facts with `where ->` and `Pre<...>`). Pure read-only `ref` functions (no `^mut` parameters, no `&^mut`, no unhandled `@Eff`/open `@`/`&`) may reference `ref` parameters strictly in covariant data-return positions (never inside `fn(...)`/`ctl(...)`/mutable containers); at call sites the compiler instantiates a fresh snapshot symbol `s_fresh` tied to the entry length/state, invalidating transient facts on overlapping writes or effects (`E0310`/`E0533`) without corrupting the return type.
   - **Closure entry clearing**: Entering any closure body (`\... -> ...`) drops all DBM facts depending on non-`Stable` paths, retaining only `Stable(p)` facts.

### Type Identity and Subtyping

Ril has **no implicit numeric widening** and **no structural width subtyping** on closed records (`E0301`).

```ril
fn diverge() -> never { panic("stop") }

let n: int = diverge()                         -- OK: never <: T
let opt: ?int = if true { Some(1) } else { diverge() }
let ok_cb: fn(int) @io -> int = \x -> x        -- OK: pure fn <: @io fn
-- let bad_num: f64 = 1                        -- Error [E0301]: no implicit int -> f64 widening
-- let bad_rec: .{ x: int } = .{ x: 1, y: 2 } -- Error [E0302]: closed records have no width subtyping
```

Subtyping $S <: T$ holds **only** for:
1. **Type equivalence** ($S \equiv T$): expands transparent `type A = B` aliases (nominal types—including `sub`/`pkg`-visible wrappers—always retain distinct nominal identity `<A> != <Rep>` and convert explicitly via `A::(...)` and `x::_`).
2. **Bottom type**: `never <: T` for every well-formed `T`.
3. **Refinement, range, sized-array, and literal-union implication**: For plain immutable values and read-only `ref` views, `Ref(B, phi1) <: Ref(B, phi2)` when $C.\Phi \models \forall v.\; \phi_1(v) \Rightarrow \phi_2(v)$ (covering `0..n <: int`, `[n]T <: []T`, `"GET" <: "GET" | "POST" <: str`, and `A |> P <: A`). Mutable/writable slots (`mut`/`^mut`/`var`) are strictly invariant (`E0306`).
4. **Covariant immutable wrappers and generic ADTs**: `?S <: ?T` when $S <: T$; `!<S1, E1> <: !<S2, E2>` when $S_1 <: S_2 \land E_1 <: E_2$; immutable `[]S <: []T` when $S <: T$; and immutable nominal/sum generic ADTs whose type parameters occur strictly in covariant immutable data positions (mutable/invariant containers, `var`/`mut`/`^mut` fields, and contravariant callable parameter positions require $S \equiv T$).
5. **Callable subtyping** (via `MatchCallable`): accepts broader parameter types, returns a narrower result type, matches concrete access modes and return provenance, and stays within bounded effect/state sets.

### Generic Parameters, Defaults, and Static Kinds

Declarations admit abstract type parameters (`T`), compile-time value parameters (`cap: int`), storage/access mode parameters (`S: Meta::Slot`, `A: Meta::Access`), and effect row parameters (`@E`, `@E: fn`). Type declarations (`type`, `TypeFunctionExpr`) admit trailing generic defaults (`E0316` non-trailing, `E0320` forward reference; prohibited on `fn`/`meta fn`, `E0317`).

```ril
fn add<T: int | f64>(a: T, b: T) -> T { a + b }
fn min_ord<T: Orderable>(a: T, b: T) -> T { if a < b { a } else { b } }
assert(add(2, 3) == 5 && add(1.5, 0.5) == 2.0 && min_ord("b", "a") == "a")

type MinCap = \n: int, lo: int -> n >= lo
type Chunk<T = int, cap |> Positive |> MinCap<1> = 64, A: Meta::Access = mut> = .{ A data: []T }
type DefaultChunk = Chunk<>
type FrozenChunk  = Chunk<int, 1, Meta::Access::Immut> -- OK: 'Meta::Access::Immut' (or 'let') selects plain immutable member access
```

```ril
-- Rejected generic declarations and arguments:
type WrongCheck = \n: int -> <str>
type Checked<n: int |> WrongCheck> = int
-- type BadCheck = Checked<1>                   -- Error [E0306]: static value check must return 'bool'
-- type BadOrder<T = int, U> = (T, U)           -- Error [E0316]: non-trailing generic default
-- fn bad_fn_def<T = int>(x: T) -> T { x }      -- Error [E0317]: generic defaults prohibited on functions
-- type BadGenFwd<A = B, B = int> = (A, B)      -- Error [E0320]: forward generic default reference 'B'
-- type BadChunk = Chunk<int, 0>                -- Error [E0323]: fails static constraint 'Positive'
-- type BadKind = Chunk<int, str>               -- Error [E0323]: type supplied to static value parameter
-- let bad_union: Orderable = 1                 -- Error [E0318]: closed type set cannot be a runtime/storage type
-- type BadArity = Option<int, str>             -- Error [E0340]: generic arity mismatch
-- let bad_empty = []                           -- Error [E0344]: element type undetermined
-- fn dyn_cap(n: int) -> () { let _: Chunk<int, n> = .{ data: [] } } -- Error [E0814]: non-static value argument
```

- **Three static kinds (`K-KIND-STRATUM`, `E0306`)**: Every static-layer entity has one of three kinds: (1) `Type` (first-class data types such as `int`, `0..n`, `[n]T`, `int |> NonZero`, `"GET" | "POST"`), (2) `Erased(B)` for `B in {int, bool, str, bytes}` (pure erased scalars such as `n`, `42`, `In<k, m>`, `Len<xs>`, which denote singleton types in type positions), or (3) unapplied/partially applied `type` functions `K_1 -> ... -> K_ret`. Writing an unapplied `type` function where `Type` is expected (e.g., `x: NonZero`) fails `E0306` (write `x: int |> NonZero`, `x |> NonZero`, or `x |> Positive`).
- **Closed type sets (`T: int | f64`, `T: Orderable`, `To: NextState<From>`)**: Closed type sets may be written inline (`int | f64`), named via top-level type alias (`type Orderable = int | f64 | str | bytes`), or computed by a Type Function returning `<A | B>` or empty `<never>`. Every member is checked at definition time (`E0301`), each instantiation selects one concrete member (`E0306`; empty `<never>` domains admit no instantiation), and `meta match <T>` over all members is exhaustive (redundant `_` triggers the `unreachable_match_arm` lint). Heterogeneous closed type sets are valid strictly as generic domain bounds, quoted compile-time type values (`<A | B>`), top-level aliases, and `meta match` patterns; using them in runtime storage, parameter, return, or compound-type positions fails `E0318` (homogeneous value literal unions such as `"GET" | "POST"` are first-class runtime types).
- **Static type checks (`T |> Check<Args>`)**: Passes `T` first; holds iff `Check<T, Args>` returns `true` or preserves `T` ($T \not\equiv \text{never} \wedge \text{Check}\langle T, \text{Args} \rangle \equiv T$) (`E0301`, `E0306`).
- **Static value checks (`cap: int |> NonZero`, `cap |> Positive |> MinCap<1>`)**: Runs after kind checking and substitution; accepts `true`, rejects `false` (`E0323`), and fails `E0306` on any non-`bool` result. `Meta::KeyOf<T>` (`val |> Meta::KeyOf<T>` $\equiv$ `Meta::KeyOf<val, T>`) validates field keys of `T`.
- **Strict parameter kinds (`E0306`, `E0323`, `E0814`, `E0340`, `E0344`)**: Ordinary values and type values cannot supply type parameters (`E0306`; pass explicit types or infer them via generic type parameters). Type syntax adapts one-way to a declared `Type<T>` static value parameter. `Meta::Slot` (`Let`, `Var`) and `Meta::Access` (`Immut`, `Ref`, `Mut`, `SharedMut`) live in the `Meta` namespace; generic arguments for `Slot`/`Access` parameters accept both enum constructors and keyword shorthands (`let`/`var`, `mut`/`^mut`/`ref`).

```ebnf
GenericParams         ::= "<" GenericParamDecl { "," GenericParamDecl } [ "," ] ">"
GenericParamDecl      ::= TypeParamDecl | StaticValueParamDecl | ModeParamDecl | EffectParamDecl
EffectParamDecl       ::= "@" PascalCase [ ":" "fn" ] [ "=" EffectArg ]
EffectArg             ::= "@" "(" ")" | EffectAnnot
TypeParamDecl         ::= PascalCase [ TypeConstraint ] [ "=" TypeExpression ]
TypeConstraint        ::= [ ":" TypeKind ] { "|>" PipelineConstraint }
TypeKind              ::= TypeSetKind | TypeReference | "Type" | RecordConstraint
TypeSetKind           ::= TypePrefix "|" TypePrefix { "|" TypePrefix }
PipelineConstraint    ::= RefinementPred
StaticValueParamDecl  ::= ValueName ( ":" TypeExpression { "|>" PipelineConstraint } | "|>" PipelineConstraint { "|>" PipelineConstraint } ) [ "=" Expression ]
RecordConstraint      ::= ".{" RecordConstraintField { "," RecordConstraintField } "," RecordTail [ "," ] "}"
                        | ".{" RecordTail [ "," ] "}"
RecordConstraintField ::= [ RecordFieldMode ] FieldLabel ( ":" TypeExpression | StaticProof { StaticProof } )
ModeParamDecl         ::= PascalCase ":" ModeKindReference [ "=" ModeLiteral ]
ModeKindReference     ::= [ "Meta::" ] ( "Slot" | "Access" )
GenericArgs           ::= "<" [ GenericArg { "," GenericArg } [ "," ] ] ">"
GenericArg            ::= EffectArg | TypeExpression | Expression | ModeLiteral
ModeLiteral           ::= "let" | "var" | "mut" | "^mut" | "ref"
```

### Type Definition Boundaries

Effects (`@Eff`), state clauses (`&^mut`, `&up`), and open effect/state markers (`@`, `&`, `@&`) belong exclusively on `CallableType` arrows and function declarations:

```ril
-- type BadEff = @io                   -- Error [E0330]: effect is not a data type
-- type BadState = &up                 -- Error [E0331]: state clause is not a data type
-- type BadVar { Run(int) @io }        -- Error [E0332]: effect suffix on sum variant
-- type BadFld = .{ x: int @io }       -- Error [E0333]: effect suffix on non-callable field
-- type BadBnd<T: @io> = T             -- Error [E0334]: effect bound on generic parameter
-- type BadTFn = \T @io -> <T>         -- Error [E0335]: effect annotation on type function
-- let bad_val: str @io = "hi"         -- Error [E0613]: effect annotation on value binding
```

| Invalid placement | Diagnostic |
| :--- | :---: |
| Bare `@Eff` or open `@` as a `TypeDecl` target | `E0330` |
| Bare `&^mut` / `&up` or open `&` as a `TypeDecl` target | `E0331` |
| Effect or state suffix on a sum variant | `E0332` |
| Effect or state suffix directly on a non-callable record/tuple field | `E0333` |
| Effect or state bound on a generic parameter (`<T: @io>`) | `E0334` |
| Effect or state annotation on a `TypeFunctionExpr` (`\T @io -> <T>`) | `E0335` |
| Effect annotation on a value binding or array type (`let x: str @io`) | `E0613` |

---

## Bindings, Expressions, Control Flow, and Pattern Matching

### Binding Modes and Storage Matrix

| Form | Slot rebinding | Interior access | Required source |
| :--- | :---: | :--- | :--- |
| `let x = e` | Fixed (`E0501`) | Deeply immutable (`E0520`) | Snapshot free of live writers/refs (`E0535`) |
| `var x = e` | Reassignable | Deeply immutable (`E0520`) | Snapshot free of live writers/refs (`E0535`) |
| `let mut x = e` | Pinned (`E0502`) | Writable; existing root sharing requires acknowledgment | Unbound `new`-qualified / constructor `SharedObject` (forbids `ctl(...)` and value types, `E0402`); contained shared sources remain shared |
| `var mut x = e` | Reassignable | Writable; existing root sharing requires acknowledgment | Unbound `new`-qualified / constructor `SharedObject` (forbids `ctl(...)`, `E0532`; cannot anchor `let ref`, `E0531`; cannot promote to `new` at scope exit, `E0546`) |
| `let ^mut x = e` | Pinned (`E0502`) | Shared writable | Existing writable binding (bare or `^mut` result) or `new` `&up` closure retaining a `^mut`/shared local source |
| `var ^mut x = e` | Reassignable | Shared writable | Writable binding (bare on init; `^mut` marker on replacement). A fresh `new`-qualified initial object requires later shared reception. |
| `let ref x = e` | Pinned (`E0502`) | Read-only live view (`E0520`) | Pinned `let mut`, non-`var` `ref` view, immutable shared object, or `new`-qualified composite / `&up(ref)` closure carrying live `ref` sources (`E0531` on `var` / `var ref`, `E0543` on pure/immutable temporary) |
| `var ref x = e` | Reassignable | Read-only live view (`E0520`) | Eligible source whose scope encloses `x` (`ref expr` or `ref` view on replacement; `E0357`, `E0531`, `E0543`, `E0604`) |

```ebnf
LetDecl               ::= [ Visibility ] "let" UnmodifiedPattern [ ":" TypeExpression ] { StaticProof } "=" Expression
LetMutDecl            ::= "let" "mut" UnmodifiedPattern [ ":" TypeExpression ] "=" Expression
SharedMutDecl         ::= "let" "^mut" UnmodifiedPattern [ ":" TypeExpression ] "=" Expression
                        | "var" "^mut" ( ValueName | Wildcard ) [ ":" TypeExpression ] "=" Expression
VarDecl               ::= "var" ( ValueName | Wildcard ) [ ":" TypeExpression ] "=" Expression
VarMutDecl            ::= "var" "mut" ( ValueName | Wildcard ) [ ":" TypeExpression ] "=" Expression
LetRefDecl            ::= "let" "ref" UnmodifiedPattern [ ":" TypeExpression ] "=" Expression
VarRefDecl            ::= "var" "ref" ( ValueName | Wildcard ) [ ":" TypeExpression ] "=" Expression
ModePreservingBinding ::= "let" "via" UnmodifiedPattern [ ":" TypeExpression ] "=" Expression
```

### Immutable, Mutable, Shared, and Read-Only View Bindings

```ril
-- 1. Pinned immutable, writable ('mut'), shared ('^mut'), and live read-only ('ref') bindings:
type Doc = .{ var title: str }
let fixed_doc  = Doc.{ title: "v0" }
let mut draft  = Doc.{ title: "v1" }
let ^mut shared = draft                -- Explicit shared writable binding
let ref reader  = draft                -- Pinned read-only live view

shared.title = "v2"
draft.title  = "v3"
assert(reader.title == "v3")

-- Rejected on pinned bindings:
-- fixed_doc = Doc.{ title: "v1" }     -- Error [E0501]: plain 'let' slot cannot be reassigned
-- let mut bad_unack = draft           -- Error [E0510]: shared alias requires '^mut' acknowledgment
-- reader.title = "v4"                 -- Error [E0520]: 'ref' grants no write authority
-- draft = Doc.{ title: "new" }        -- Error [E0502]: 'let mut' binding is pinned
-- let ref bad_temp = Doc.{ title: "x" } -- Error [E0543]: unanchored temporary cannot bind 'let ref'
```

```ril
-- 2. Reassignable 'var' and 'var ref' slots:
type Doc = .{ var title: str }
let fixed_doc = Doc.{ title: "v0" }
let mut draft = Doc.{ title: "v1" }
draft.title = "v2"
var slot = Doc.{ title: "snap1" }
slot = Doc.{ title: "snap2" }          -- OK: slot replacement of immutable snapshots
-- let ref bad_obs = slot              -- Error [E0531]: reassignable 'var' cannot anchor 'let ref'

var ref cur_view = fixed_doc
cur_view = ref draft                   -- OK: 'var ref' reassignment takes explicit 'ref'
-- cur_view = fixed_doc                -- Error [E0357]: 'var ref' slot requires 'ref' expression
-- let ref bad_vref = cur_view         -- Error [E0531]: reassignable 'var ref' cannot anchor 'let ref'
```

```ril
-- 3. Collection element modes match strictly:
type Doc = .{ var title: str }
let fixed_doc = Doc.{ title: "v0" }
let mut docs: []Doc = [fixed_doc]      -- Plain immutable elements
Array::push(mut docs, fixed_doc)
let mut views = [ref fixed_doc]        -- Explicit 'ref' synthesizes '[ref]Doc'
Array::push(mut views, ref fixed_doc)

-- Rejected on collection elements:
-- let mut bad_views: [ref]Doc = [fixed_doc] -- Error [E0357]: plain element != '[ref]Doc'
-- Array::push(mut views, reader)      -- Error [E0531]: mutable collection 'ref' slot rejects local live 'ref' view
```

### Expression Grammar and Precedence

| Precedence (high → low) | Operators / forms | Associativity |
| :---: | :--- | :---: |
| 1 | `.` `?.` `f(...)` `Tag(...)` `f \...` `a[i]` `a?[i]` `?` `Type.{...}` `::` | Left |
| 2 | Unary `-` `!` `~` `ref e` `^mut e` `meta e` | Right |
| 3 | `*` `/` `%` | Left |
| 4 | `+` `-` | Left |
| 5 | `<<` `>>` | Left |
| 6 | `&` | Left |
| 7 | `^` | Left |
| 8 | `\|` | Left |
| 9 | `..` `..=` | Non-associative |
| 10 | `\|>` `\|> ref` `\|> mut` `\|> ^mut` (with optional step `?`), `e as SupType` | Left |
| 11 | `==` `!=` `<` `<=` `>` `>=` | Non-associative |
| 12 | `&&` | Left (short-circuit) |
| 13 | `\|\|` | Left (short-circuit) |
| 14 | `??` | Right (short-circuit) |
| 15 | `=` `+=` `-=` `*=` `/=` `%=` `&=` `\|=` `^=` `<<=` `>>=` | Non-associative (`E0701`) |

*(Note: `let ... else` is a `Statement` form, and `where` (`BlockWhereClause`) is a trailing `Block` clause rather than an expression operator.)*

- **Lexical Adjacency (`E0338`)**: Function and constructor calls attach `(` (`parse(s)`, `Ok(42)`, `Ok()`, `Rect(10.0, 20.0)`), array/map indexing attaches `[` (`xs[0]`), and named record constructions attach `.{` (`User.{ id: 1 }`).
- **Call-Site Argument Markers (`E0406`, `E0338`)**: At the top level of a call `Argument`, leading `mut`, `ref`, or `^mut` always parses as `ArgumentMode` (`E0406` if mismatched against a plain or `new` parameter or constructor payload). Calling a unit variant, unit nominal, or concrete record type with `(...)` fails `E0338`.
- **Expression Holes (`...`, `E0360`)**: `...` has type `never`, satisfies any expected type and access mode during partial checking, and suppresses cascading `E0527` / `E0549` diagnostics along paths ending in `...`, while failing complete builds with `E0360: UnfinishedExpressionHoleError`.

```ril
type Buf = .{ var len: int }
-- fn draft_fill(mut buf: Buf) -> int {
--     ...                                -- Error [E0360]: unfinished expression hole in complete build
-- }
```

```ebnf
Expression               ::= AssignmentExpr | AnonFnExpr | AccessorExpr
AssignmentExpr           ::= AssignTarget AssignmentOperator Expression
                           | FallbackExpr
AssignTarget             ::= ValueName | MemberExpr | IndexExpr
AssignmentOperator       ::= "=" | "+=" | "-=" | "*=" | "/=" | "%="
                           | "&=" | "|=" | "^=" | "<<=" | ">>="
FallbackExpr             ::= LogicalOrExpr [ "??" ( FallbackExpr | AnonFnExpr | AccessorExpr ) ]
LogicalOrExpr            ::= LogicalAndExpr { "||" LogicalAndExpr }
LogicalAndExpr           ::= ComparisonExpr { "&&" ComparisonExpr }
ComparisonExpr           ::= PipelineExpr [ RelOperator PipelineExpr ]
RelOperator              ::= "==" | "!=" | "<" | "<=" | ">" | ">="
PipelineExpr             ::= BitwiseOrExpr { PipelineStep }
PipelineStep             ::= "|>" [ ArgumentMode ] ( AnonFnExpr | AccessorExpr | InPipelineStep | PipelineTarget [ TrailingClosure ] ) [ "?" ]
                           | "as" TypeReference
InPipelineStep           ::= "in" "(" ( RangeExpr | Expression ) ")"
RangeExpr                ::= BitwiseOrExpr [ ( ".." | "..=" ) BitwiseOrExpr ]
SliceRangeExpr           ::= [ BitwiseOrExpr ] ( ".." | "..=" ) [ BitwiseOrExpr ]
BitwiseOrExpr            ::= BitwiseXorExpr { "|" BitwiseXorExpr }
BitwiseXorExpr           ::= BitwiseAndExpr { "^" BitwiseAndExpr }
BitwiseAndExpr           ::= ShiftExpr { "&" ShiftExpr }
ShiftExpr                ::= AdditiveExpr { ( "<<" | ">>" ) AdditiveExpr }
AdditiveExpr             ::= MultiplicativeExpr { ( "+" | "-" ) MultiplicativeExpr }
MultiplicativeExpr       ::= UnaryExpr { ( "*" | "/" | "%" ) UnaryExpr }
UnaryExpr                ::= ( "-" | "!" | "~" ) UnaryExpr
                           | MetaExpr
                           | ObserveExpr
                           | SharingExpr
                           | PostfixExpr
MetaExpr                 ::= "meta" "(" IdentifierList ")" Block
                           | "meta" UnaryExpr
IdentifierList           ::= Identifier { "," Identifier } [ "," ]
ObserveExpr              ::= "ref" PostfixExpr
SharingExpr              ::= "^mut" PostfixExpr
PostfixExpr              ::= CallExpr | MemberExpr | IndexExpr | RawExpr
                           | PostfixExpr "?"
                           | AtomExpr
                           | Block
CallExpr                 ::= PostfixExpr "(" [ ArgumentList ] ")" [ TrailingClosure ]
                           | PostfixExpr TrailingClosure
TrailingClosure          ::= AnonFnExpr | AccessorExpr
ArgumentList             ::= Argument { "," Argument } [ "," ]
Argument                 ::= [ ValueName ":" ] [ ArgumentMode ] Expression
ArgumentMode             ::= "mut" | "ref" | "^mut"
TupleIndex               ::= Digit { Digit }
MemberExpr               ::= PostfixExpr ( "." | "?." ) ( FieldLabel | TupleIndex | "(" Expression ")" )
IndexExpr                ::= PostfixExpr [ "?" ] "[" ( Expression | SliceRangeExpr ) "]"
RawExpr                  ::= PostfixExpr "::_"
PipelineTarget           ::= AtomExpr
                           | PipelineTarget "(" [ ArgumentList ] ")"
                           | PipelineTarget ( "." | "?." ) ( FieldLabel | TupleIndex | "(" Expression ")" )
                           | PipelineTarget [ "?" ] "[" ( Expression | SliceRangeExpr ) "]"
                           | PipelineTarget "::_"
AtomExpr                 ::= Literal
                           | HoleExpr
                           | WrapExpr
                           | InExpr
                           | DynamicMemberExpr
                           | QualifiedName [ GenericArgs ]
                           | MappedRecordExpr
                           | RecordExpr
                           | MappedTupleExpr
                           | TupleExpr
                           | ArrayExpr
                           | MapExpr
                           | TypeQuoteExpr
                           | IfExpr | MatchExpr | RecurLoopExpr | RecurJumpExpr | WithExpression
                           | "(" Expression ")"
InExpr                   ::= "in" "(" Expression "," ( RangeExpr | Expression ) ")"
WrapExpr                 ::= TypeReference "::(" [ ArgumentList ] ")"
HoleExpr                 ::= "..."
TypeQuoteExpr            ::= "<" TypeExpression ">"
RecordExpr               ::= [ TypeReference ] ".{" [ RecordSpread | RecordValueField { "," RecordValueField } [ "," RecordSpread ] [ "," ] ] "}"
RecordSpread             ::= ".." Expression
RecordValueField         ::= [ MemberMode ] FieldLabel [ ":" Expression ]
TupleExpr                ::= "(" Expression "," Expression { "," Expression } [ "," ] ")"
ArrayExpr                ::= "[" [ Expression { "," Expression } [ "," ] ] "]"
MapExpr                  ::= "[" ":" "]"
                           | "[" MapEntry { "," MapEntry } [ "," ] "]"
MapEntry                 ::= Expression ":" Expression
```

### Arithmetic, Bitwise, Relational, and Logical Operators

Ril operators are strictly typed with no implicit numeric or string coercions:

```ril
assert(7 / 3 == 2 && -7 / 3 == -2 && -7 % 3 == -1)
assert((~0 == -1) && ((-8 >> 2) == -2) && ((1 << 100) > 0))
fn safe_div_shift(a: int, d |> NonZero, k |> Nat) -> int { (a / d) >> k }
assert(safe_div_shift(40, 5, 1) == 4)
```

```ril
-- Rejected operator uses:
-- let bad_str_add = "a" + "b"          -- Error [E0327]: '+' is numeric only; write '"{a}{b}"'
-- let bad_div = 10 / 0                 -- Error [E0361]: zero or unproved divisor
-- fn bad_dyn_div(a: int, b: int) -> int { a / b } -- Error [E0361]: divisor not proved non-zero
-- let bad_shl = 1 << -3                -- Error [E0361]: negative or unproved shift count
-- let bad_bit = true & false           -- Error [E0327]: bitwise '&' requires 'int'
```

- **Arithmetic (`+`, `-`, `*`, `/`, `%`, unary `-`)**:
  - Defined exclusively on `(int, int) -> int` and `(f64, f64) -> f64` (`E0327` on `str`, `bytes`, or `bool`; strings combine via interpolation `"{a}{b}"`).
  - Integer `/` truncates toward zero and `%` satisfies `(a / b) * b + (a % b) == a`.
  - Integer `/` and `%` require a static proof that the divisor is non-zero (`E0361: DivisionOrShiftDomainError` otherwise), satisfied by non-zero literals/`meta let` constants, refinement/range types (`d |> NonZero`, `d |> Positive`), or `if`/`recur`/`match` narrowing (`d != 0`, `d > 0`, `d < 0`).
  - Explicit numeric conversions, parsing, and proved integer helpers live in `Numeric`: `Numeric::to_f64(n: int) -> f64`, `Numeric::to_int_exact(x: f64) -> new ?int`, `Numeric::to_int_trunc(x: f64) -> new ?int`, `Numeric::parse_int(text: str) -> new ?int`, `Numeric::parse_f64(text: str) -> new ?f64 |> Finite`, `Numeric::cmp(a: int, b: int) -> new Ordering`, `Numeric::pow(base: int, exp |> Nat) -> int`, `Numeric::div_euclid(a: int, b |> NonZero) -> int`, `Numeric::rem_euclid(a: int, b |> NonZero) -> |> Nat`, `Numeric::abs(x: int) -> |> AbsOf<x>`, `Numeric::min(a: int, b: int) -> |> AtMost<a> |> AtMost<b>`, `Numeric::max(a: int, b: int) -> |> AtLeast<a> |> AtLeast<b>`, and `Numeric::clamp(x: int, lo: int, hi |> AtLeast<lo>) -> |> Between<lo, hi>`. Prelude `Math` provides `PI`, `EULER`, IEEE-754 `f64` math primitives with refined postconditions (`floor`/`ceil`/`round`/`trunc` with `FinitePreserving`, `sqrt` with `SqrtPost`, `exp` with `ExpPost`, `sin`/`cos` with `UnitTrigPost`, plus `pow`/`ln`/`tan`/`atan2`), classification (`is_nan` with `-> |> IffNaN<x>`, `is_infinite`, `is_finite` with `-> |> IffFinite<x>`), `cmp`, and `f64`-specialized `abs` (`AbsPost`), `min`/`max` (`MinMaxPost`), and `clamp` (`ClampPost`).
- **Bitwise & Shifts (`~`, `&`, `|`, `^`, `<<`, `>>`)**:
  - Defined exclusively on `int` (`E0327` elsewhere) with infinite-width two's-complement semantics (`~x == -x - 1`, `x >> k` arithmetic floor shift).
  - Bit shifts `<<` and `>>` require a static proof that the shift count is non-negative (`k >= 0`, `E0361` otherwise), satisfied by non-negative literals/`meta let` constants, `k |> Nat`, `len(...)`, `Numeric::abs(...)`, or narrowing guards.
- **Equality & Ordering (`==`, `!=`, `<`, `<=`, `>`, `>=`)**:
  - `==` / `!=` require same-type operands (`E0301`, `E0305` on distinct nominals) recursively excluding callables, `ctl(...)` continuations, and `Derived<T>` (`E0327`). Structural equality over cyclic shared-object graphs is coinductive and terminates.
  - `f64` follows IEEE-754 (`NaN != NaN`, `-0.0 == 0.0`); `?T == None` / `!= None` tests the option tag even when `T` lacks equality.
  - Map keys and `Set` elements additionally forbid `f64` and mutable member modes (`E0328`).
  - Static type-value exception: `Type<A>` and `Type<B>` may represent different types; `<A> == <B>` holds iff `A` and `B` are type-equivalent (`!=` is its complement), regardless of value equality.
  - `<`, `<=`, `>`, `>=` apply to same-type `int`, `f64`, `str` (lexicographic UTF-8 scalar order), and `bytes` (`E0327` elsewhere).
- **Logical (`!`, `&&`, `||`)**: Require `bool` operands (`E0350`); `&&` and `||` short-circuit left-to-right.

### Indexing, Slicing, and Static Field Projection

```ril
let xs = [10, 20, 30, 40]
let part = xs[1..3]
let text = "hello, 世界"
assert(part[0] == 20 && part[1] == 30 && xs?[9] == None && text[0..5] == "hello")
let m = ["port": 8080]
assert(m?["port"] == Some(8080) && m?["host"] == None)
if in("port", m) {
    assert(m["port"] == 8080)           -- Proved present via 'in(...)'
}

type Cell = .{ var v: int }
let mut cells = [Cell.{ v: 1 }]
let ref elem = cells[0]
assert(elem.v == 1)
cells |> mut Array::push(Cell.{ v: 2 }) -- OK: 'elem' last use has ended
```

```ril
-- Rejected indexing & live-hold overlaps:
-- let _ = m["missing"]                 -- Error [E0362]: map key not statically proved present; use 'm?["missing"]' or 'in("missing", m)'
-- let _ = "abc"[0]                     -- Error [E0352]: 'str' element access uses 'String::scalar_at'
-- let _ = Some(1).0                    -- Error [E0337]: sum has no '.0' projection
-- let ref elem = cells[0]; cells |> mut Array::push(Cell.{ v: 2 }); assert(elem.v == 1) -- Error [E0537]
```

- **Arrays `[M]T`, `bytes`, and Proof-by-Narrowing (`E0362`)**: Direct indexing `xs[i]` / `b[i]`, indexed assignment `xs[i] = v`, `Array::swap(mut xs, i, j)`, `Array::remove(mut xs, i)`, `String::scalar_at(text, i)`, and `Array::insert(mut xs, i, v)` require a static bounds proof (`0 <= i < Len<xs>` via `0..Len<xs>`, `0..n`, or `InBounds<xs>`, or `0 <= i <= Len<xs>` via `WithinLen<xs>` for `Array::insert`; `E0362: UnprovedBoundsError` otherwise). Boundary-checked alternatives require no proof: `xs?[i] -> ?T`, `b?[i] -> ?int`, `Array::first`, `Array::last`, `Array::pop`, and `Array::pop_front`. Single-element bracket indexing on `str` fails `E0352` (use `String::scalar_at` with an `InBounds` proof); dynamic bracket indexing on records fails `E0324`.
- **Slicing (`s[a..b]`, `s[a..=b]`, `s?[a..b]`)**: Direct slicing `s[a..b]` requires static local bounds proof (`0 <= a <= b <= Len<s>`, `E0362` otherwise); safe slicing `s?[a..b]` returns `?T`. The static prover tracks exact slice length conservation (`Len<s[a..b]> == b - a`, `Len<s[a..=b]> == b - a + 1`, `Len<s[..k]> == k`, `Len<s[..k]> + Len<s[k..]> == Len<s>`, including on `Some(part)` unwraps of `s?[a..b]`). Slicing produces a fresh `new`-qualified array on `[M]T` (preserving element modes; binding directly to `let ref` fails `E0543`), a Unicode-scalar sub-string on `str`, and a byte sub-sequence on `bytes`.
- **Maps `[K: M V]`**: Direct map reads `m[k]` and compound assignments `m[k] += v` require a static key-membership proof (`k |> In<m>`, `In<k, m>`, `if in(k, m)`, `if m?[k] != None`, or `m[k] = v`; `E0362` otherwise). Boundary lookup `m?[k] -> ?V` requires no proof; direct slot assignment `m[k] = v` inserts or updates key `k`.
- **Container Element Holds (`E0537`)**: On live `[M]T` and `[K: M V]` containers, `xs[i]`, `xs?[i]`, and `m?[k]` establish scoped element holds bounded by the container; mutating or resizing the container while a `ref`/`mut` hold is active fails `E0537` (and overlapping writes during callback traversal fail `E0523`/`E0524`).
- **Tuple & static field projection (`t.0`, `r.(key)`)**: `t.0` projects tuple elements (`E0312` out of bounds; `E0337` on sums, records, collections, or primitives). `r.(key)` projects an accessible record field or tuple slot using a compile-time `meta` key validated by `Meta::KeyOf<T>`.

### Text and Byte Operations

Strings combine via interpolation `"{left}{right}"` or `String::join`. Prelude modules `String` and `Bytes` provide dual-phase text, diagnostic formatting, and byte operations:

```ril
type Pair = .{ var id: int, label: str }
let mut p = Pair.{ id: 6, label: "ok" }
p.id = 7
assert(String::repr(ref p) == #".{ id: 7, label: "ok" }"# && String::repr(Some(3)) == "Some(3)")
assert(String::starts_with("src/lexer.ril", "src/") && String::ends_with("src/lexer.ril", ".ril"))
assert(Bytes::from_array([65, 66]) == Some(bytes"AB") && Bytes::from_array([256]) == None)
assert(String::decode_utf8(String::encode_utf8("Ril")) == Some("Ril"))
assert(String::decode_utf8(bytes"\xC0\xAF") == None)
```

- **`String::repr<T>(via value: T) -> str`**: Pure dual-phase diagnostic formatter accepting plain values/snapshots or `ref` shared-object views (`E0401` on `ref` value types; `mut`/`^mut`/`new` markers rejected).
  - Formats primitives, escaped `str`/`bytes` literals, tuples, collections (`Set([...])` for `Set<T>`, deterministic insertion order for maps and sets), transparent records/sums, and accessible nominal wrappers transparently as their underlying representation (rendering runtime reference cycles as `"..."`).
  - Formats `sub`/`pkg`-sealed nominal and sum types outside their defining scope or package, callables, `ctl(...)` continuations, and `Derived<T>` handles as `"<TypeName>"` (or `"<fn>"` / `"<ctl>"`).
- **String helpers**: `String::join(via parts: []str, separator: str) -> str` joins parts in array order and returns an empty string for an empty array. `String::split(text: str, separator: str) -> new []str |> NonEmpty`, `String::starts_with(text: str, prefix: str) -> |> ImpliesAtLeastLen<text, prefix>`, `String::ends_with(text: str, suffix: str) -> |> ImpliesAtLeastLen<text, suffix>`, `String::scalar_at(text: str, index |> InBounds<text>) -> |> Between<0, MAX_SCALAR>`, `String::scalars(text: str) -> new []int`, `String::from_scalars(via values: []int) -> new ?str`.
- **UTF-8 & Bytes helpers**: `String::encode_utf8(text: str) -> bytes`, `String::decode_utf8(data: bytes) -> new ?str` (`None` on ill-formed UTF-8), `Bytes::to_array(data: bytes) -> new []int |> SameLen<data>`, `Bytes::from_array(via values: []int) -> new ?bytes |> SameLen<values>` (`None` outside `0..=255`). Direct byte reads use proved `b[i] -> int` (`E0362`) or boundary `b?[i] -> ?int`.

### Pipeline and Fallible Operators

```ril
type Config = .{ host: ?str }
type Route  = .{ pair: (str, int) }
fn resolve_host(cfg: ?Config) -> str { cfg?.host ?? "localhost" }
fn parse_pos(s: str) -> new !<int, str> { if s == "80" { Ok(80) } else { Err("bad") } }
fn check_port(p: int) -> new !<int, str> { if p > 0 { Ok(p) } else { Err("zero") } }
fn load_port(raw: str) -> new !<int, str> { Ok(raw |> parse_pos? |> check_port?) }

let maybe_r: ?Route = Some(Route.{ pair: ("db", 5432) })
assert(maybe_r?.pair.1 == Some(5432) && [10, 20]?[1] == Some(20))

let mut buf = [1, 2]
buf |> mut Array::push(3)
assert(buf |> ref len == 3 && resolve_host(None) == "localhost")
assert(load_port("80") == Ok(80) && load_port("x") == Err("bad"))
```

```ril
-- Rejected pipeline, propagation, fallback, and safe-navigation forms:
-- let _ = (maybe_r?.pair).1            -- Error [E0337]: parentheses end '?.' chain, yielding '?(str, int)'
-- clone(ref buf) |> mut Array::push(4) -- Error [E0410]: '|> mut' requires an addressable writable path
-- let top_q = Ok(1)?                   -- Error [E0205]: '?' outside function/closure frame
-- let _ = 1 |> 2                       -- Error [E0338]: pipeline target is not callable
-- let _ = 42?                          -- Error [E0712]: '?' requires Result or Option
-- fn bad_prop() -> int { None? }       -- Error [E0713]: enclosing return type is not Option
-- let _ = 42 ?? 0                      -- Error [E0714]: '??' requires Option '?T'
-- let _ = Ok(1) ?? 0                   -- Error [E0714]: '??' applies strictly to Option '?T'
-- let _ = 42?.host                     -- Error [E0715]: '?.' requires optional '?T' receiver
-- fn bad_fb(o: ?int) -> int { o ?? return 0 } -- Error [E0120]: control transfer prohibited in '??'; use 'let ... else'
```

- **Mode-Aware Pipelines (`x |> [mode] f(a) [\...] [?]`)**: Evaluates `x`, then `f` and remaining arguments left-to-right (`E0338` if `f` is non-callable), passing `x` as the first argument under `[mode]`. An optional trailing `?` propagates on that step's call result (`x |> f(a)?` ≡ `(f(x, a))?`):

| Pipeline form | Equivalent call | Left-operand requirement |
| :--- | :--- | :--- |
| `x \|> f` / `x \|> f(a)` | `f(x)` / `f(x, a)` | `Expression` (immutable snapshot, value copy, or lexical `via`) |
| `x \|> ref f` / `x \|> ref f(a)` | `f(ref x)` / `f(ref x, a)` | `Expression` (scoped read-only `ref` access) |
| `x \|> mut f` / `x \|> mut f(a)` | `f(mut x)` / `f(mut x, a)` | Addressable writable path (`E0410` on non-addressable or temporary expressions) |
| `x \|> ^mut f` / `x \|> ^mut f(a)` | `f(^mut x)` / `f(^mut x, a)` | Addressable writable path (`E0410` on non-addressable or temporary expressions) |

- **Error/Option Propagation (`expr?`)**: Valid inside ordinary functions or closures (`E0205` at module/`sub` top-level). Preserves the `Ok`/`Some` payload's own mode, `new` qualification, and contained sources (a `new` sum wrapper does not make an existing payload `new`):
  - On `!<T, E>` (`E0712` on non-`Result`/non-`Option`): unwraps `Ok(v)` to `v`, or returns `Err(e)` (widening `e` when $E \preceq_{\text{sum}} E_{\text{ret}}$; incompatible enclosing return types fail `E0713`).
  - On `?T`: unwraps `Some(v)` to `v`, or returns `None` when the enclosing callable returns `?U` (`E0713` otherwise).
- **Right-Associative Option Fallback (`opt ?? b ?? c`)**:
  - Strictly `?T ?? T` (`E0714` on non-`Option` left operand, including `Result`); evaluates the right operand lazily only on `None`. Control transfers (`return`, `recur(...)`) are prohibited as `??` fallback operands (`E0120`; use `let Pat = expr else { ... }` or `match`).
- **Safe Navigation (`opt?.field`, `opt?[idx]`)**:
  - `?.` requires `?T` (`E0715`); `?[` accepts direct or `?`-wrapped `[M]T`, `[K: M V]`, `str` (slice), and `bytes` (slice) (`E0352` / `E0715`).
  - Within an unparenthesized postfix chain, `?.` / `?[` short-circuits `None` to the end of the chain and lifts the result once to `?R` without double-wrapping.

### Record Construction and Assignments

```ril
var a = 1
var b = 2
a += b
b += 1
assert(a == 3 && b == 3)
-- 10 = 20                             -- Error [E0503]: invalid assignment target
-- a = b = 3                           -- Error [E0701]: chained assignment is prohibited
```

- **Record construction & spread (`[Alias].{ [MemberMode] field: expr, shorthand, ..spread }`)**: Must initialize every non-defaulted field (`E0307` missing, `E0302` unexpected, `E0210` duplicate). Shorthand `.{ id, name }` desugars to `.{ id: id, name: name }`. An optional trailing `..expr` copies all remaining fields not explicitly written before it (explicit fields override `spread` fields); `mut` shared fields require a `new`/promoted source (`E0510`), overwriting a `linear` field fails `E0625`, transferring unmentioned `linear` fields consumes the source (`E0549`), and `Derived<T>` spreads preserve draft confinement (`E0607`). On anonymous `.{ ... }`, `[ MemberMode ]` declares the field's mode (or a `ref expr` value synthesizes a `ref` field; `var` is never synthesized, `E0357`). On record aliases `Alias.{ ... }`, fields inherit `Alias`'s declared modes (written `[ MemberMode ]` must match, `E0357`; `ref` fields require a `ref`-mode expression). Nominal records wrap via `Nominal::(.{ ... })` (`Nominal.{ ... }` fails `E0338`). Range syntax (`..` / `..=`) is valid strictly in `recur` loop initializers and jump arguments, slice indices (`xs[a..b]`, `xs?[..b]`), type expressions (`0..n`, `1..=65535`), and match patterns (`E0120` as standalone value expressions).
- **Assignment Semantics (`target = expr`, `target += expr`, ...)**: Assignment is a `()`-typed expression and does not chain (`a = b = 1` fails `E0701`). Compound assignments evaluate `target`'s receiver/index expression exactly once.
- **Valid `AssignTarget`**: Must be a `var` variable, a `var` record field on a `mut`/`^mut` path, an element of a `mut`/`^mut` array/map, or a field/tuple slot on a confined `mut Derived<T>` path.
  - Fails `E0501` on `let` or plain fields, `E0502` on pinned `let mut`/`let ref`, `E0503` on temporaries or non-`Derived` tuple slots, and `E0362` on unproved map compound assignment `m[k] += v`.

### Block Expressions and Local Declarations

A block evaluates its statements top-to-bottom and yields its trailing expression (or `()` if empty, terminated by `;`, or ending in a declaration/statement such as `let`, `var`, `use`, `with` statement, `defer`, or `let ... else`). Local `fn`, `meta fn`, `type`, and `eff` declarations are hoisted into a trailing `where` clause:

```ril
fn compute_tree() -> int {
    let base = 10
    sum(Tree::Node(Tree::Leaf(1), Tree::Leaf(2))) -- Returning 'Tree::Leaf(1)' from 'compute_tree' would fail E0315
where
    type Tree { Leaf(int); Node(Tree, Tree) }
    fn sum(t: Tree) -> int {
        match t {
            Tree::Leaf(v)    -> v + base
            Tree::Node(l, r) -> sum(l) + sum(r)
        }
    }
}
assert(compute_tree() == 23)
```

```ril
-- Rejected block declaration and initialization orders:
-- let bad_self = bad_self + 1         -- Error [E0207]: 'bad_self' used before initialization
-- fn seq_fn() -> int { 1 }            -- Error [E0703]: move local 'fn' to trailing 'where' clause
-- let early = sum(Tree::Leaf(1))      -- Error [E0207]: 'sum' captures 'base' before 'base' is initialized
-- where let bad_where_let = 1         -- Error [E0702]: value bindings are prohibited in 'where'
-- where eff EscEff { fn ping() -> () } -- Unhandled EscEff::ping() in block fails E0618
```

- **Hoisted `BlockWhereClause` (`E0702`, `E0703`)**: Local `fn`, `meta fn`, `type`, and `eff` declarations belong in the block's trailing `where` clause (`E0703` if placed in `StatementSequence`); value bindings (`let`, `var`), `sub`, or statements inside `BlockWhereClause` fail `E0702`.
- **Initialization Order (`E0207`)**: All `BlockWhereClause` items form one mutually recursive scope hoisted across the block. Value bindings (`let`, `var`) enter scope strictly after their initializer completes; calling a `where` helper before an outer local it captures is initialized fails `E0207`.
- **Local Type Confinement (`E0315`)**: Local nominal and sum types declared in `SignatureWhereClause` or `BlockWhereClause` cannot escape in the enclosing signature or outer mutable storage (transparent `type` aliases in `SignatureWhereClause` expand cleanly, and block-local `where type Raw(...)` helper nominals inside `type` functions export under qualified identity `Owner::Raw`).
- **Local Effects & Visibility (`E0618`, `E0703`, `E0120`)**: Block-local `eff` effects must be handled inside their declaring block (`E0618`), and visibility modifiers (`pub`, `pkg`) are prohibited (`E0703` / `E0120`).

```ebnf
Block             ::= "{" [ StatementSequence ] [ BlockWhereClause ] "}"
StatementSequence ::= Statement { Separator Statement } [ Separator ]
Statement         ::= UseDecl
                    | MetaLetDecl
                    | LetDecl | LetMutDecl | SharedMutDecl
                    | VarDecl | VarMutDecl | LetRefDecl | VarRefDecl
                    | ModePreservingBinding
                    | LetElseStmt
                    | DeferStatement
                    | WithStatement
                    | ControlTransfer
                    | Expression
BlockWhereClause  ::= "where" BlockWhereItem { Separator BlockWhereItem } [ Separator ]
BlockWhereItem    ::= FunctionDecl | LocalTypeDecl | EffectDecl | MetaFnDecl
Separator         ::= ";" | Newline
```

### Conditional and Loop Expressions

```ril
fn binary_search(xs: [n]int, target: int) -> new ?(0..n) {
    recur 0..len(xs) as lo..hi {
        match {
            lo >= hi          -> None
            xs[mid] == target -> Some(mid)
            xs[mid] < target  -> recur(lo: mid + 1)
            _                 -> recur(hi: mid)
        where
            let mid = lo + (hi - lo) / 2
        }
    }
}

fn find_odd_sum() -> int {
    recur 1..=10 as i, 0 as acc {
        match {
            i > 7      -> acc
            i % 2 == 0 -> recur(i: i + 1)
            _          -> recur(i + 1, acc + i)
        }
    } else {
        acc
    }
}

assert(find_odd_sum() == 16 && binary_search([2, 5, 9], 5) == Some(1))
```

```ril
-- Rejected control-flow forms:
-- if 1 { () }                                         -- Error [E0350]: condition must be 'bool'
-- let _ = if true { 1 } else { "no" }                 -- Error [E0351]: incompatible branch types 'int' and 'str'
-- recur()                                             -- Error [E0707]: 'recur(...)' outside a 'recur' loop
-- recur 0 as i { 1 + recur(i + 1) }                   -- Error [E0707]: 'recur(...)' must be in tail position
-- recur 0..5 as i { if i == 2 { recur(i + 1) } }      -- Error [E0707]: single-cursor recur without 'else' must diverge on every body path
-- recur 0..5 as lo..hi { if lo < hi { recur((lo - 1)..hi) } } -- Error [E0323]: range jump expands bounds
-- recur 0 as i, 1 as acc { recur(i: i + 1, i: i + 2) } -- Error [E0210]: duplicate named recur argument
-- recur 0 as i { recur(nope: i + 1) }                 -- Error [E0204]: unknown named recur slot
-- recur 0 as i, 0 as acc { let acc = 1; recur(i: i + 1) } -- Error [E0203]: omitted slot 'acc' shadowed by local binding
```

- **Conditionals (`E0120`, `E0350`, `E0351`)**: `if cond { a } else { b }` requires `cond: bool` (`E0350`) and a common join type across normal branches (`E0351`). Without `else`, the `then` block must have type `()` or `never`. Multi-way conditional branches use guard `match { cond -> ...; _ -> ... }` (or `meta match { ... }` for compile-time branching); chaining `else` directly with `if` or `meta if` fails `E0120`. `if` conditions also support `&&`-separated `let`-chains (`if let Some(a) = x && a > 0 && let Ok(b) = f(a)`), matching partial patterns left-to-right.
- **`recur` Loops (`recur [inits] [LoopSpec] { ... } [else { ... }]` and tight `recur(...)`)**:
  - **State initializers & access modes (`E0120`, `E0410`, `E0510`)**: Each initializer `[mode] expr as pat` evaluates left-to-right once on loop entry. Plain slots bind deeply immutable snapshots (`let`); shared-object slots additionally admit `ref`, `^mut`, `via`, and `new`-only `mut` modes (`var` is prohibited, `E0120`; `mut` rejects already-bound outer sources, `E0510`; value types reject access modes, `E0410`). Zero-argument `recur { ... }` declares a stateless loop driven by tight `recur()`.
  - **Single-cursor & dual-endpoint ranges (`K-RECUR-RANGE`, `E0323`, `E0707`, `E0120`)**:
    - Single-cursor `a..b as i` (or `a..=b as i`) snapshots entry bounds `(a_0, b_0)` once, checks `i < b_0` (or `i <= b_0`) before each iteration (seeding `a_0 <= i < b_0` inside the body), and requires every jump to satisfy `i <= i'` (`E0323` if moving backward). Without `else`, the loop returns `()` and requires every body path to end in `recur(...)`, `return`, `?`, or `panic` (`E0707` otherwise); with `else { ... }`, the loop joins normal body exits with the `else` block (where loop state bindings remain in scope, `b_0 <= i` holds, and `recur(...)` targets any enclosing outer `recur`). An `else` block without a single-cursor initializer fails `E0120`.
    - Dual-endpoint `a..b as lo..hi` (or `a..=b as lo..=hi`) imposes no entry `a <= b` requirement; it anchors `(a_0, b_0)`, maintains monotonic containment `a_0 <= lo && hi <= b_0`, and checks non-expansion `lo <= lo' && hi' <= hi` on every jump (`E0323`; shrinking to empty `lo' >= hi'` is valid). Inside `lo < hi` (or `lo <= hi`), `a_0 <= lo < hi <= b_0` discharges indexing `xs[lo]`, `xs[hi - 1]`, and `xs[mid]` without extra annotations. When the loop body resizes an outer collection `xs`, `b_0 == Len<xs>` is soundly dropped so stale upper bounds cannot discharge `xs[i]`.
  - **Positional & named partial updates (`E0203`, `E0204`, `E0210`, `E0314`)**: Tight `recur(...)` (no intervening whitespace before `(`) accepts either full positional arguments matching slot arity or named partial updates `recur(slot: expr, ...)` listing only changed slots (including `lo`/`hi` endpoints of a `lo..hi` pattern; omitted slots carry forward unchanged). Mixing positional and named arguments or passing empty `recur()` to a stateful loop fails `E0314`; duplicate labels fail `E0210`; unknown labels fail `E0204`; omitting a state slot shadowed by an inner local binding fails `E0203`.
  - **Strict tail position (`E0707`)**: Tight `recur(...)` has type `never`, must match the types and modes of the innermost enclosing `recur` initializers, and must occur in strict tail position of that innermost `recur`. Tail position passes through `if`/`match`/blocks, non-`ctl` `with`, statement-level `if cond { recur(...) }`, and diverging `let Pat = expr else { recur(...) }`. Non-tail expression positions, jumps outside any `recur`, and jumps crossing a closure, `defer`, `with ctl`, or targeting an outer `recur` fail `E0707`. Non-`recur(...)` exit branches (plus any `else` block) determine the `recur` expression's value type via `K-JOIN` (a `recur` whose every path jumps or diverges has type `never`).
  - **Iteration-end `defer`, `linear`, and `Result` (`E0549`, `E0625`, `E0720`)**: Every `recur(...)` jump evaluates next-iteration arguments first, runs armed iteration-local `defer` cleanups LIFO (and pops iteration-local non-`ctl` `with` handlers), then binds the next state and jumps in constant stack space (never incurring `@abort` stack overflow). Must-consume linear values / `ctl(...)` may be threaded 1:1 as `recur` state parameters (including unchanged carry-through); consuming an outer linear value inside `recur` fails `E0549`, draining a linear container until the solver proves `Len<xs> == 0` on loop exit satisfies `E0625`, and uninspected `Result`s cannot be discarded across a jump (`E0720`).
  - **Loop invariants & termination (`where Rank<...>` / SCT)**: `recur` admits optional inline named predicates and a braceless `where` clause (`RefinementPred`, `Rank<e1, ...>`, and local `type` declarations; `->` exit syntax is forbidden, `E0120`) verified on entry and every `recur(...)` back-edge (`E0323`). Explicit `where Rank<...>` measures and automatic GC-cycle-safe Lee–Jones–Ben-Amram size-change termination (clearing `@diverge` for decreasing lower-bounded integers/lengths/range widths and deeply immutable strictly positive algebraic substructures not traversing sealed representations) are specified in [Static Refinements, Termination, and the Layered Proof Solver](#static-refinements-termination-and-the-layered-proof-solver).
  - **Standard traversal combinators**: `Range::{each, each_inclusive, fold}` (`std/core`), `Array::{each, try_each, each_indexed, build, map, filter, fold, ...}` (`std/array`), and `Map::{entries, each, ...}` (`std/map`) are implemented directly via `recur`.
- **Control Transfers (`E0707`)**: `return [expr]` exits the innermost enclosing `fn` or `\... ->` closure (`return` ≡ `return ()`; escaping a `defer` or nested `ctl`-handling `with` boundary fails `E0707`, while top-level `return`/`?` under a function-level statement `with ctl` completes the innermost enclosing top-level `with ctl` boundary).

```ebnf
IfExpr          ::= [ "meta" ] "if" ConditionChain Block
                    [ "else" Block ]
ConditionChain  ::= ConditionItem { "&&" ConditionItem }
ConditionItem   ::= "let" [ "mut" | "ref" | "^mut" | "via" ] UnmodifiedPattern "=" Expression
                  | Expression
RecurLoopExpr   ::= "recur" [ RecurInitList ] [ LoopSpec ] Block [ "else" Block ]
RecurInitList   ::= RecurInit { "," RecurInit } [ "," ]
RecurInit       ::= [ "mut" | "ref" | "^mut" ] RecurArgExpr "as" RecurPattern
RecurPattern    ::= SinglePattern [ ":" TypeExpression | StaticProof { StaticProof } ]
RecurArgExpr    ::= RangeExpr | Expression
LoopSpec        ::= { QualifiedName [ GenericArgs ] } [ "where" LoopWhereList ]
LoopWhereList   ::= LoopWhereItem { Separator LoopWhereItem } [ Separator ]
LoopWhereItem   ::= RefinementPred | LocalTypeDecl
RecurJumpExpr   ::= "recur" "(" [ RecurJumpArg { "," RecurJumpArg } [ "," ] ] ")"
RecurJumpArg    ::= [ ValueName ":" ] [ "mut" | "ref" | "^mut" ] RecurArgExpr
ControlTransfer ::= "return" [ Expression ]
```

### Let-Else Bindings

`let Pat = expr else { ... }` unpacks a partial pattern on the happy path and requires the `else` block to diverge (`never`):

```ril
pub type PortNum = 1..=65535

fn validate(header: ?str, raw_port: int, check: fn(str) -> !<(), str>) -> new !<(str, PortNum), str> {
    let Some(str["Bearer ", ..token]) = header else { return Err("missing bearer") }
    if !in(raw_port, 1..=65535) { return Err("invalid port") }
    let Ok() = check(token) else { return Err("invalid token") }
    Ok((token, raw_port))
}
```

```ril
-- Rejected let / let-else patterns:
-- let Some(x) = header             -- Error [E0345]: partial pattern in 'let' without 'else'
-- let () = ()                      -- Lint [zero_binding_let]: zero-binding pattern binds no names
-- let Some(y) = header else { () } -- Error [E0321]: 'else' block must diverge ('never')
-- let x |> Positive = raw else { return 0 } -- Error [E0810]: static '|>' refinement cannot be tested in 'let ... else'
```

- **Diverging `else` (`E0321`)**: On pattern mismatch, `else` must diverge (`never` via `return`, `recur(...)`, `panic`, or `?`; normal completion fails `E0321`). `let ... else` allows zero-binding assertions such as `let Ok() = check() else { ... }`. Static `|>` refinements cannot be tested in `let ... else` (`E0810`; use `if in(...)` or a runtime predicate function returning a singleton `bool` refinement).
- **Plain `let` (`E0345`)**: `let Pat = expr` without `else` requires an always-matching pattern (`E0345`). Non-wildcard zero-binding patterns such as `let () = f()` or `let Marker = m` (except unit must-consume `linear` types) are flagged by the default `zero_binding_let` lint.

```ebnf
LetElseStmt ::= "let" [ "mut" | "ref" | "^mut" | "via" ] UnmodifiedPattern "=" Expression "else" Block
```

### Pattern Matching

Patterns mirror construction syntax across records, tuples, sum variants, nominal types (`::(...)`), arrays, `int`/`f64` ranges, `str[...]` slices, and range-bind pairs (`lo..hi`), alongside scrutineeless guard `match { ... }`:

```ril
type UserId(int)
type Step { Resume(ctl() -> int); Empty }

fn classify_packet(raw: str) -> str {
    match raw {
        str["{{", ..body, "}}"] -> "json:{body}" -- Non-overlapping: len(raw) >= 2 ("{" does not match)
        str["GET ", ..path]     -> "get:{path}"
        _                       -> "other"
    }
}

fn check_idx(a: [n]int, raw: int) -> new ?(0..n) {
    let n_rt = len(a)                              -- Bridge erased 0-quantity 'n' to Stable runtime value
    if !in(raw, 0..n_rt) { return None }           -- Runtime range check narrows DBM statically
    Some(raw)
}

fn classify_port(raw: int) -> str {
    match raw {
        1..=65535 -> "port:{raw}"                  -- Native range pattern narrows DBM statically
        _         -> "invalid"
    }
}

fn run_step(s: Step) -> int {
    match s {                                    -- Destructive match consumes linear 'ctl(...)' payload
        Step::Resume(k) -> k()
        Step::Empty     -> 0
    }
}

fn test_patterns() -> () {
    let UserId::(uid) = UserId::(42)
    let [head, ..tail] = [10, 20, 30] else { panic("empty") }
    assert(classify_packet(#"{ok}"#) == "json:ok" && classify_packet(#"{"#) == "other")
    assert(check_idx([10, 20], 1) == Some(1) && classify_port(443) == "port:443")
    assert(uid == 42 && head == 10 && tail == [20, 30] && run_step(Step::Empty) == 0)
}
test_patterns()
```

```ril
-- Rejected pattern and match forms:
-- match true { true -> 1 }                       -- Error [E0303]: non-exhaustive match (missing 'false')
-- match raw { _ -> "a"; "dead" -> "b" }          -- Lint [unreachable_match_arm]: unreachable match arm
-- match (1, 2) { (x, 2) | (1, y) -> 0; _ -> 1 }  -- Error [E0346]: or-pattern binder mismatch
-- let (dup, dup) = (1, 2)                        -- Error [E0347]: duplicate binder 'dup'
-- match 5 { 10..5 -> 0; _ -> 1 }                 -- Error [E0348]: empty range pattern
-- match raw { str[..a, ..b] -> a; _ -> "" }      -- Error [E0349]: multiple '..' in str[...]
-- let .{ mut fixed } = .{ fixed: [1, 2] }        -- Error [E0521]: cannot bind 'mut' from immutable record
-- let (mut bad_slot, _) = ([1], [2])             -- Error [E0551]: tuple slot cannot decompose as 'mut'
-- fn bad_cap(a: [n]int, raw: int) -> int { match raw { 0..n -> 1; _ -> 0 } } -- Error [E0817]: erased 0-quantity index 'n' in runtime range pattern
```

| Pattern rule | Requirement |
| :--- | :--- |
| Construction symmetry (`E0120`, `E0314`, `E0349`) | Records and record aliases unpack via `.{ a, b }`, `.{ a, .. }` (anonymous ignore; forbids discarding `linear` `E0625` or fallible `!<T, E>` `E0720`), or `.{ a, ..rest }` (trailing named rest binding remaining accessible fields as a record; forbids capturing sealed fields `E0308` or extracting `linear` from `ref`/call-scoped `mut` `E0528`); sum variants via `Some(x)` / `Shape::Rect(w, h)`; payload nominal types via `UserId::(id)` / `User::(.{ id })` (`E0314` tuple arity; `E0349` invalid pattern expression or `{expr}` interpolation) |
| Scrutineeless guard `match` (`E0303`, `E0702`) | `match { cond -> e1; let pat = v -> e2; _ -> e3 [where ...] }` (when `{` immediately follows `match`; parenthesize `match ({ ... }) { ... }` to match a block scrutinee) evaluates arms top-to-bottom. Optional trailing `where` hoists `let` bindings and local declarations visible across all arms (`E0702` on disallowed items). Pure `Stable` (or side-effect-free) condition arms feed DBM `unsat` exhaustiveness (`E0303`) |
| Strict static/runtime phase boundary (`E0810`, `E0817`) | Static `|>` refinements and erased `type` functions never execute in runtime branching (`match`, `if let`, `let ... else`, or `in(...)`; `E0810`). Use native `RangePattern` (`lo..hi`, `lo..=hi`), `in(x, lo..hi)`, or explicit runtime predicate functions returning singleton `bool` refinements (`fn is_even(n: int) -> Even<n>`) — all of which feed directly into DBM narrowing and proof discharge |
| Or-patterns, ranges, range-binds & slices (`E0346`–`E0349`, `E0409`, `E0548`, `E0817`) | `P1 \| P2` alternatives bind identical names, types, and modes (`E0346`); no duplicate binders (`E0347`). Range patterns (`lo..hi`, `lo..=hi`, `lo..`, `..hi`, `..=hi`) match `int` or `f64` against pure, non-consuming bound expressions and feed directly into DBM narrowing (`E0409`/`E0548`; erased `0`-quantity indices fail `E0817`; statically constant empty `int` ranges fail `E0348`; `f64` `NaN` never matches). Range-bind patterns `lo..hi` / `lo..=hi` are valid only in `recur` headers to destructure range initializers. `[a, ..rest, z]` and `str["pre", ..rest, "suf"]` allow at most one `..` (`E0349`); array `..rest` yields a `new` slice; `str[...]` requires non-empty literal segments with `len(s) >= len(prefix) + len(suffix)` |
| Exhaustiveness & reachability (`E0303`) | `match` must cover every value — including homogeneous value literal unions (`"GET" \| "POST"`) and DBM-proved residual `unsat` (`E0303`; guarded arms do not contribute coverage). Unreachable arms are flagged by the default `unreachable_match_arm` lint |
| Modes & linear decomposition (`E0402`, `E0521`, `E0551`, `E0549`) | Value and linear `ctl(...)` binders forbid `ref`/`mut`/`^mut` (`E0402`). Requesting `mut`/`^mut` from immutable/`ref` fails `E0521`; mutable decomposition of immutable tuple/fixed sub-slots fails `E0551`. Prefix mode applies to root and unmodified leaves (`E0412` on `via` without enclosing `via`). Matching or binding a linear `ctl(...)` container destructively consumes the scrutinee (`E0549`) and transfers the inner `ctl(...)` obligation to the pattern binders |

```ebnf
MatchExpr            ::= [ "meta" ] "match" GuardMatchBlock
                       | [ "meta" ] "match" [ "mut" | "ref" | "^mut" | "via" ] Expression "{" [ MatchArm { Separator MatchArm } [ Separator ] ] "}"
GuardMatchBlock      ::= "{" [ GuardArm { Separator GuardArm } [ Separator ] ] [ GuardWhereClause ] "}"
GuardArm             ::= "_" "->" ( Expression | ControlTransfer )
                       | ConditionChain "->" ( Expression | ControlTransfer )
GuardWhereClause     ::= "where" GuardWhereItem { Separator GuardWhereItem } [ Separator ]
GuardWhereItem       ::= LetDecl | FunctionDecl | MetaFnDecl | LocalTypeDecl | EffectDecl
MatchArm             ::= Pattern [ "if" Expression ] "->" ( Expression | ControlTransfer )
Pattern              ::= OrPattern
OrPattern            ::= SinglePattern { "|" SinglePattern }
UnmodifiedPattern    ::= UnmodifiedSingle { "|" UnmodifiedSingle }
SinglePattern        ::= RangeBindPattern
                       | UnmodifiedSingle
                       | BindingModifier ValueName
RangeBindPattern     ::= ValueName ( ".." | "..=" ) ValueName
UnmodifiedSingle     ::= SubsetPattern
                       | WrapPattern
                       | ConstructorPattern
                       | PatternAtom
                       | RangePattern
                       | TypePattern
SubsetPattern        ::= TypeReference "as" ( [ BindingModifier ] ValueName | Wildcard )
ConstructorPath      ::= { "Super" "::" } { PathSegment "::" } PascalCase [ GenericArgs ]
WrapPattern          ::= ConstructorPath "::(" [ PatternList ] ")"
ConstructorPattern   ::= ConstructorPath "(" [ PatternList ] ")"
PatternAtom          ::= LiteralPattern
                       | WildcardPattern
                       | ValueName
                       | ConstructorPath
                       | "(" [ PatternList ] ")"
                       | ArrayPattern
                       | StrPattern
                       | RecordPattern
PatternList          ::= Pattern { "," Pattern } [ "," ]
BindingModifier      ::= "var" [ "mut" | "^mut" | "ref" ]
                       | "mut" | "^mut" | "ref" | "via"
ArrayPattern         ::= "[" [ ArrayPatternElement { "," ArrayPatternElement } [ "," ] ] "]"
ArrayPatternElement  ::= ".." [ ValueName ] | Pattern
StrPattern           ::= "str[" StrPatternElement { "," StrPatternElement } [ "," ] "]"
StrPatternElement    ::= StringLiteral | RawStringLiteral | ".." [ ValueName ]
RecordPattern        ::= ".{" [ RecordPatternField { "," RecordPatternField } [ "," ] ] "}"
RecordPatternField   ::= ".." [ ValueName ]
                       | [ BindingModifier ] FieldLabel [ ":" Pattern ]
LiteralPattern       ::= [ "-" ] NumericPattern | StringLiteral | RawStringLiteral
                       | ByteStringLiteral | "true" | "false"
NumericPattern       ::= IntLiteral | FloatLiteral
WildcardPattern      ::= "_"
RangePattern         ::= BitwiseOrExpr ( ".." | "..=" ) [ BitwiseOrExpr ]
                       | ( ".." | "..=" ) BitwiseOrExpr
```

### Flow-Sensitive Type Narrowing

Conditions using `== None`, `!= None`, `!`, `&&`, `||`, `let`-chains (`if let Some(a) = x && a > 0 && let Ok(b) = f(a)`), `in(x, target)` (or `x |> in(target)`), singleton `bool` return predicates (`-> In<k, m>`, `-> (expr)`), and early-exit `if` / `recur` / guard `match` checks narrow `?T` bindings, field paths, closed type-set domains (`meta if in(<T>, <Orderable>)`), and numeric/length/membership facts in-place across subsequent guarded paths:

```ril
type Cell = .{ var val: ?int }

fn check_narrowing(mut cell: Cell, via hook: fn() & -> (), eff_cb: fn() @ -> (), nested: ??int) -> int {
    var local: ?int = Some(10)
    if local == None {
        -- if local != None { return 0 }        -- Error [E0311]: contradictory 'None' narrowing
        return 0
    }
    let ok = local + 1                          -- Sequential flow narrowed 'local' to 'int'
    local = None
    -- let _ = local + 1                        -- Error [E0310]: 'local' narrowing invalidated by assignment

    if nested != None {
        if nested == None { return ok }         -- OK: 'nested: ??int' unwrapped one optional layer to '?int'
    }
    if cell.val != None {
        hook()
        -- let _ = cell.val + 1                 -- Error [E0533]: open-state '&' call may alias live 'cell.val'
    }
    if cell.val != None {
        eff_cb()
        -- let _ = cell.val + 1                 -- Error [E0533]: open-effect '@' call may invoke stateful handler
    }
    let snap = clone(ref cell)
    cell.val = None
    if snap.val != None { ok + snap.val } else { ok } -- OK: immutable 'snap' survives 'hook()' and 'cell' writes
}
```

- **Optional unwrapping**: `x != None` (or `!(x == None)`) narrows `x: ?T` by one optional layer to `T`; `if x == None { return ... }` narrows subsequent sequential flow to `T`.
- **Contradictory test (`E0311`)**: Testing `== None` or `!= None` when disjoint from the active optional state of a single-layer `?T` fails `E0311: ContradictoryNarrowingError` (nested `??T` unwraps one layer at a time).
- **Write invalidation (`E0310`)**: Immutable `let` paths through immutable fields narrow without depth limit. Reassigning `var`, writing an overlapping mutable path, or calling an `@Eff` whose enclosing `with` arm writes that path invalidates the narrowing (`E0310: InvalidatedNarrowingAccessError`).
- **Unknown alias / handler hazard (`E0533`)**: Across an open-state (`&`, `@&`), open-effect (`@`), or unhandled `@Eff` / `ctl` call—or a `^mut` write not proved disjoint from a live path (`ref` does not prove independence; `clone` into `let` does)—reading the prior live narrowing fails `E0533: AliasedNarrowingHazardError`. An uncaptured local `var x: ?T` preserves its narrowing across one-shot `ctl` suspension, whereas captured `var` and live `mut`/`ref`/`^mut` paths invalidate (`E0310` / `E0533`).
- **Solver fact seeding, transfer, and invalidation (`E0361`, `E0362`, `E0323`)**: Control-flow guards (`if`, `let`-chains, `match` / guard-`match` arms with fallthrough negation, `K-RECUR-RANGE` monotonic containment, singleton `bool` returns, `in(k, c)`, `m?[k] != None`, slice length conservation, and nominal/refinement invariants) seed facts into the 4-layer proof solver ([Static Refinements, Termination, and the Layered Proof Solver](#static-refinements-termination-and-the-layered-proof-solver)), which discharges `/`/`%`/`<<`/`>>` (`E0361`), bounds/slicing/map membership (`E0362`), residual `unsat` exhaustiveness (`E0303`/`E0351`), and refinement obligations (`E0323`). Built-in transfer tracks exact `+1` (`Array::push`/`insert`), length preservation (`Array::swap`/`reverse`/`sort`/`sort_by`, `xs[i] = v`, `clone`, `::_`), `-1` / `<= old` (`Array::pop`/`pop_front`/`remove`), `== 0` (`Array::clear`), and key invalidation (`Map::remove`/`pop_entry`/`clear`, `Set::remove`/`clear`); all other writes, container-resizing calls, active `defer` mutations before exit, and open-state/open-effect calls soundly invalidate affected facts (while preserving uncaptured confined `let mut` / value `var` locals). Entering any closure clears all solver facts referencing non-`Stable` paths (`K-CLOSURE-NO-LIVE-FACT`).

---

## Functions, Closures, and Callables

### Named Function Declarations and Contrast Matrix

| Declaration form | Syntax | Phase | Effects & state |
| :--- | :--- | :--- | :--- |
| Ordinary `fn` | `fn f(...) [@Eff] [&State] -> T { ... }` | Runtime (dual-phase core ops in static eval) | Explicit `@Eff` & minimal `&State` (`E0510`, `E0529`, `E0612`, `E0626`) |
| Compile-time `meta fn` | `meta fn f(...) -> T { ... }` | Static (`TypeEval`/`MetaValue`; entered from runtime via `meta expr`) | Pure only (`E0813`); type-value/callable/resource-free (`E0812`, `E0816`) |
| Type function | `type F = \... -> ...` | Static (Exit B, erased) | Pure only (`E0335`); returns `Type<U>` or erased scalar (`int`, `bool`, `str`, `bytes`) |
| Built-in bodyless `fn` | Bodyless `fn` in `std/*` stdlib `.ril` | Per built-in specification | Must match registered primitive identity & signature (`E0902`, `E0909`) |

```ebnf
FunctionDecl         ::= { MetaAttr } [ Visibility ] "fn" ValueName [ GenericParams ]
                         "(" [ ParameterList ] ")" ReturnSpec
                         [ SignatureWhereClause ] [ Block ]
SignatureWhereClause ::= "where" SignatureWhereList
SignatureWhereList   ::= SignatureWhereItem { Separator SignatureWhereItem } [ Separator ]
SignatureWhereItem   ::= LocalTypeDecl | FunctionDecl | MetaFnDecl | WherePredicate
WherePredicate       ::= [ "->" ] RefinementPred
ParameterList        ::= Parameter { "," Parameter } [ "," ]
Parameter            ::= RegularParam | MetaParam
RegularParam         ::= [ ParameterMode ] ( ValueName | Wildcard )
                         [ ":" TypeExpression ] { StaticProof }
                         [ "=" Expression ]
MetaParam            ::= "meta" ( ValueName | Wildcard ) [ ":" TypeExpression ]
                         { "|>" PipelineConstraint } [ "=" Expression ]
ParameterMode        ::= "mut" | "^mut" | "ref" | "new" | "via"
ReturnSpec           ::= [ EffectAnnot ] [ StateAnnot ] "->" ReturnType
StaticProof          ::= "|>" RefinementPred
ReturnType           ::= [ ReturnMode ] ( TypeExpression | StaticProof { StaticProof } )
ReturnMode           ::= "new"
                       | "infer"
                       | ( "ref" | "^mut" ) "(" ReturnSources ")"
ReturnSources        ::= ValueName { "|" ValueName }
```

#### Dual-Tier Where Invariants

A bodied `fn` or `meta fn` supports two braceless `where` tiers: a signature-level `where` before `{` (visible to signature types/guards and body) and a block-level `where` at the end of `{ ... }` (body-only):

```ril
pub fn map_fallible<T, R, E>(xs: []T, step: StepFn<T, R, E>) @io -> new !<[]R, E>
where
    type StepFn<Input, Out, Fail> = fn(Input) @io -> !<Out, Fail>
{
    let mut out: []R = []
    recur 0..len(xs) as i..n {
        if i < n {
            Array::push(mut out, step(xs[i])?)
            recur((i + 1)..n)
        }
    }
    Ok(out)
where
    fn _helper_tag() -> int { 1 }
}
```

```ril
-- Rejected where-clause placements and scope references:
-- fn bad_braced(x: int) -> int where { type T = int } { x }        -- Error [E0120]: 'where' clauses do not use '{ ... }'
-- fn bad_sig_eff(x: int) -> int where eff E { fn op() -> () } { x } -- Error [E0704]: 'eff' prohibited in signature 'where'
-- fn bad_down() -> Wrap where type Wrap = .{ s: Inner } { Wrap.{ s: .{ n: 0 } } where type Inner = .{ n: int } } -- Error [E0705]
-- fn bad_sig_ref(cb: Cb) -> () { cb() where type Cb = fn() -> () }  -- Error [E0706]: signature references block 'where'
```

- **`SignatureWhereClause` (`E0704`, `E0702`, `E0120`)**: Braceless `where` list terminated by `{` on bodied functions (`where { ... }` and `pub`/`pkg` fail `E0120`). Admits local declarations (`type`, `fn`, `meta fn`; `eff`/`sub` fail `E0704`; value bindings fail `E0702`) and scope-level contract predicates (`RefinementPred` entry preconditions and `-> RefinementPred` exit postconditions, written as `Pred<args>` or `(expr)`). Bodyless functions and `eff` operations also admit scope-level `where` predicates. Visible across the signature (`PipelineConstraint`, `StaticProof`, types) and body.
- **Signature confinement (`E0706`, `E0315`)**: Types and predicates in the signature must come from `SignatureWhereClause` or an enclosing scope (`E0706` on `BlockWhereClause` references). Non-transparent local nominal and sum declarations in `SignatureWhereClause` cannot escape in the signature (`E0315`).
- **Downward isolation & uniqueness (`E0705`, `E0203`)**: `SignatureWhereClause` cannot reference `BlockWhereClause` (`E0705`); `BlockWhereClause` may reference `SignatureWhereClause`. Duplicate names across both tiers fail `E0203`.
- **Stateful `where` helpers with `SharedObject` state records**: Block-level `where` helpers read outer immutable `let` bindings directly without `&up` and list only live captured bindings in `&up(...)` (non-transitively: a helper calling another `where` helper declares only its own live captures, or bundles mutable locals into a single `SharedObject` state record captured via `&up(mut state)`):

```ril
pub fn collect_positive(xs: []int, limit: int) -> new []int {
    let mut state = State.{ out: [], seen: 0 }
    recur 0..len(xs) as i {
        visit(xs[i])
        recur(i + 1)
    }
    state.out
where
    type State = .{ mut out: []int, var seen: int }
    fn visit(x: int) &up(mut state) -> () {
        state.seen += 1
        if x > 0 && x <= limit {
            Array::push(mut state.out, x)
        }
    }
}
```

### Parameter Modes, Caller Obligations, and Defaults

Parameters forbid `var` (`E0403`; copy into a local `var` if slot replacement is needed). Concrete calls spell explicit argument mode markers (`E0405` if omitted, `E0406` if mismatched, `E0410` if `mut`/`^mut` targets a non-addressable expression):

| Formal parameter | Call-site marker | Authority & obligation |
| :--- | :---: | :--- |
| `x: T` | `expr` or `\|>` | Deeply immutable snapshot or value copy (`E0535` on live writer) |
| `ref x: T` | `ref expr` or `\|> ref` | Call-scoped read-only access to a shared-object source (`E0401` on value type `T`) |
| `mut x: T` | `mut path` or `\|> mut` | Call-scoped write access (accepts `mut` or `^mut` paths); requires reachable write (`E0527`) and source-overlap checks (`E0523`, `E0524`), and grants no retained writer |
| `^mut x: T` | `^mut path` or `\|> ^mut` | Shared writable binding; requires reachable retention beyond call scope (`E0527`; `&^mut` beyond root return) |
| `new x: T` | `expr` or `\|>` | Receives an unbound `new`-qualified `SharedObject` (`E0548` on an already-bound source or when a non-`via` `-> new` callee would erase `expr`'s contained existing sources; `E0411` on value types). Inside the callee, `x` is directly readable and writable (`x.field = ...`) and promotes back to `new` at function exit |
| `via x: T` | Mode-dependent | Instantiates static mode template from caller's supplied mode |

```ril
type Node = .{ var val: int }
fn bump_node(mut n: Node) -> () { n.val += 1 }
fn take_node(new n: Node) -> int { n.val }

fn test_params() -> () {
    let mut n0 = Node.{ val: 5 }
    bump_node(mut n0)
    let mut s0 = Node.{ val: 1 }
    let ^mut sh = s0
    bump_node(mut sh)                   -- OK: call-scoped 'mut' parameter accepts '^mut' path
    assert(n0.val == 6 && s0.val == 2)
    assert(take_node(Node.{ val: 6 }) == 6) -- OK: unbound 'new' expression satisfies 'new' parameter
}
test_params()
```

```ril
-- Rejected parameter declarations and call sites:
-- bump_node(n0)                        -- Error [E0405]: missing 'mut' marker at call site
-- bump_node(ref n0)                    -- Error [E0406]: argument mode 'ref' does not match 'mut'
-- bump_node(mut Node.{ val: 1 })       -- Error [E0410]: 'mut' requires an addressable writable path
-- bump_node(mut n0, 1)                 -- Error [E0314]: arity mismatch (expected 1, got 2)
-- let _ = take_node(n0)                -- Error [E0548]: bound local 'n0' is not an unbound 'new' expression
-- fn bad_var(var x: int) -> () { x = 1 }  -- Error [E0403]: 'var' parameter prohibited
-- fn bad_new_val(new x: int) -> int { x } -- Error [E0411]: 'new' prohibited on value type 'int'
```

#### Default Parameters and Named Arguments

```ril
fn connect(host: str, port: int = 8080, tls: bool = true) -> str {
    "{host}:{port} (tls={tls})"
}
fn step_from(start: int, delta: int = start) -> int { start + delta }

fn test_defaults() -> () {
    assert(connect("db.local", tls: false) == "db.local:8080 (tls=false)")
    assert(step_from(5) == 10)
}
test_defaults()
```

```ril
-- Rejected defaults and named arguments:
-- connect("db.local", host: "dup")       -- Error [E0325]: parameter 'host' bound twice
-- connect("db.local", prt: 90)           -- Error [E0339]: unknown parameter label 'prt'
-- fn bad_mut_def(mut n: Node = Node.{ val: 0 }) -> () { n.val += 1 } -- Error [E0404]
-- fn bad_fwd_def(a: int = b, b: int = 1) -> int { a + b }                 -- Error [E0408]
-- fn bad_io_def(s: str = { Io::println("x"); "a" }) @Io::Ops -> str { s } -- Error [E0409]
```

- **Permitted default modes (`E0404`)**: Plain, `ref`, and `meta` parameters on `FunctionDecl`, `MetaFnDecl`, and `AnonFnExpr` may declare `= default_expr`; defaults on `mut`, `^mut`, `new`, or `via` parameters fail `E0404`.
- **Default scope & purity (`E0408`, `E0409`, `E0910`, `E0510`)**:
  - Defaults may reference earlier plain immutable or `meta` parameters (`ref b: T = a` may also alias an earlier `ref a: T`). Self/forward references fail `E0408`; `@Eff`, reading live `ref` fields, referencing `mut`/`^mut`/`new` parameters, or mutable state fails `E0409`.
  - Exported callables require referenced module bindings to satisfy `E0910`; publishing a default closure capturing an earlier parameter charges `&capture` at the caller (`E0510`).
- **Evaluation & binding (`E0325`, `E0339`, `E0314`, `E0338`)**: Explicit arguments evaluate left-to-right in written order, then omitted defaults in parameter order.
  - Positional arguments bind the next unbound parameter; `label: expr` binds `label` (`E0339` unknown, `E0325` duplicate, `E0314` missing required, `E0338` non-callable).
- **`CallableType` boundary (`E0314`)**: `CallableType` carries optional parameter labels by position and strips default expressions (`E0314` when omitted through a `CallableType` value).

### Return Construction, Access Modes, and Sources

| Return form | Meaning & static check |
| :--- | :--- |
| `-> T` | Value type, `meta fn` snapshot, or existing deeply immutable `SharedObject` snapshot (`E0544` if all normal return paths of a named `fn` produce a `new`-qualified `SharedObject`; `E0528`/`E0535` if live or writable) |
| `-> new T` | `new`-qualified root with no independent surviving aliases into `new` subgraphs (`E0546`); target selects modes for `new` subgraphs while preserving contained existing sources |
| `-> ref(x \| y) T` | Read-only view rooted in formal `x` or `y`'s call-entry graph (`E0545` on local or temporary sum-subset wrapper) |
| `-> ^mut(x \| y) T` | Shared writable result rooted in `^mut` formal `x` or `y`'s call-entry graph (`E0545` on call-scoped `mut`; needs no duplicate `&^mut`, `E0529`) |
| `&return(x, ref y, ^mut z)` | Records contained existing immutable, live read-only, and shared writable object sources; normalized metadata maps each source to its return paths |

**1. Root returns (`ref(...)` and `-> new`)**:

```ril
type Node = .{ var val: int }

fn pick_ref(cond: bool, ref a: Node, ref b: Node) -> ref(a | b) Node {
    if cond { a } else { b }
}
fn make_nodes() -> new [2]Node { [Node.{ val: 1 }, Node.{ val: 2 }] }
fn make_staged() -> new [2]Node {
    let mut xs: []Node = [Node.{ val: 1 }]
    Array::push(mut xs, Node.{ val: 2 })
    xs
}
fn edit_factory(factory: fn() -> new []Node) -> int {
    let mut xs: [mut]Node = factory()         -- OK: 'new' qualification survives callable storage
    if len(ref xs) > 0 {
        xs[0].val += 1
        xs[0].val
    } else {
        0
    }
}

fn test_returns() -> () {
    let snap: []Node = make_nodes()            -- Freezes graph as immutable []Node
    let mut edit: [mut; 2]Node = make_nodes()  -- Receives 'new' graph as [mut; 2]Node
    edit[0].val = 10
    let mut shared: [^mut; 2]Node = make_nodes()
    shared[0].val += 1
    assert(snap[0].val == 1 && edit[0].val == 10 && edit_factory(make_staged) == 2)
}
test_returns()
```

**2. Contained existing sources (`&return(...)`)**:

```ril
type Cell = .{ var value: int }
type Shelf = .{ mut rows: [^mut]Cell }
type HasRows = \s: Shelf -> Len<s.rows> > 0

fn shared_shelf(^mut cell: Cell) &^mut &return(^mut cell) -> new Shelf |> HasRows {
    Shelf.{ rows: [^mut cell] }
}
fn wrap_snapshot(cell: Cell) &return(cell) -> new [1]Cell { [cell] }
fn wrap_view(ref cell: Cell) &return(ref cell) -> new [ref]Cell { [cell] }
fn wrap_option(cell: Cell) &return(cell) -> new ?Cell { Some(cell) }
fn id_new(new xs: []Cell) -> new []Cell { xs }

fn test_contained_sources() -> () {
    let mut cell = Cell.{ value: 0 }
    let mut shelf = shared_shelf(^mut cell)
    shelf.rows[0].value += 2
    assert(cell.value == 2)                  -- Independent existing source remains valid and shared

    let snapshot = Cell.{ value: 5 }
    let wrapped = wrap_snapshot(snapshot)    -- OK: every existing boundary is deeply immutable
    let mut copied: [mut; 1]Cell = clone(wrapped)
    copied[0].value += 1
    assert(snapshot.value == 5 && len(id_new([Cell.{ value: 9 }])) == 1 && copied[0].value == 6)
}
fn read_wrapped(cell: Cell) -> new ?int {
    let payload = wrap_option(cell)?         -- Existing immutable payload, despite the new Some wrapper
    Some(payload.value)
}
test_contained_sources()
```

**3. Rejected return and provenance cases**:

```ril
-- Rejected root and contained-source returns:
-- fn bad_wrap(n: Node) -> new []Node { [n] }                         -- Error [E0510]: missing '&return(n)'
-- fn bad_src(mut a: Node) -> ^mut(a) Node { a.val += 1; a }     -- Error [E0545] / [E0528]
-- fn bad_new(ref a: Node) -> new Node { a }                          -- Error [E0546]: 'ref' is not 'new'-qualified
-- type WrongShelf = .{ mut rows: [mut]Cell }
-- fn bad_shelf(^mut c: Cell) &^mut &return(^mut c) -> new WrongShelf { WrongShelf.{ rows: [^mut c] } } -- Error [E0357]
-- let bad_factory: fn(Cell) -> new []Cell = wrap_snapshot            -- Error [E0534]: existing source cannot be erased
-- let frozen = shared_shelf(^mut cell)                               -- Error [E0535]: surviving outside writer
-- let mut bad_view: [mut]Cell = wrap_view(ref cell)                  -- Error [E0522]: existing read-only element
-- let _ = id_new(wrap_snapshot(snapshot))                            -- Error [E0548]: non-'via' '-> new' rejects contained sources
-- let mut bad: [mut]Cell = wrap_snapshot(snapshot)                   -- Error [E0522]: existing element cannot gain writes
-- let mut bad_opt = wrap_option(cell)?                               -- Error [E0520]: payload itself is not new
```

- **Contained existing sources (`E0510`, `E0545`)**: Named definitions declare every contained existing object source in `&return(...)` (`E0510` if omitted); with none, `-> new` promises a complete `new` graph. `&return(x)` requires a deeply immutable source (`E0545`); value copies and plain `-> T` returns need no `&return(...)`.
- **`new` parameter forwarding (`E0548`)**: A non-`via` `new x: T` parameter cannot supply existing-source boundaries to a `-> new R` result (`E0548` at call sites when `x` carries contained existing sources). Forward arbitrary contained sources with `fn f<T>(via x: T) -> infer R`.
- **Deep source tracking (`E0546`, `E0528`)**: Sources are tracked through arbitrary nesting, cycles, and aliases; projection, pattern decomposition, `::_`, `?`, and sum re-wrapping preserve the selected subgraph's qualification.
  - An outside path back into a `new` subgraph invalidates `new` qualification (`E0546`); escalating authority on a returned existing source fails `E0528`.

### Callable Types and Signatures

#### Mandatory Signature Inference and Completion

The compiler infers complete effects and provenance for every callable body:
- **Named `fn` definitions**: Spell exact unhandled `@Eff` (`E0612`, unused `@Eff` fails `E0626`), minimal state/provenance clauses (`&^mut`, `&capture`, `&up(...)`, `&return(...)` — `E0510` missing, `E0529` excessive), and exact return modes (`-> new T`, `-> ref(x) T`, `-> ^mut(x) T` — `E0544`/`E0528`/`E0546`) unless encapsulated by `via`/`infer`. Named `fn`s returning a `new` `SharedObject` declare `-> new T` (`E0544`).
- **Form separation (`E0538`)**: `&up` and `&up(ref)` appear only on `CallableType`; concrete `&up(x)` appears only on local named `fn`s (`E0538`).
- **Anonymous closures (`\... -> ...`)**: Infer their exact callable signature. Closures cannot capture linear `ctl(...)` continuations (`E0625`). Written `@Eff` / `&State` / `: Type` annotations constrain inference.

#### Closed, Open, and Polymorphic Effect and State Sets

Omitted sets are closed empty (`@()` explicitly denotes the empty effect row in generic arguments). `@` (any effects, including `ctl`), `@fn` (direct effects only: `@io` and `fn`-op effects, forbidding `ctl`, `E0616`), `&`, and `@&` open compiler-tracked effect/state bounds on `CallableType` in parameters, record fields, and collection elements (`E0547` on `EffectOpDecl`, on named definitions' outer arrows, or on local `where` functions capturing open-effect callables via `&up(...)`). Named functions taking open-effect callback parameters propagate invoked callback effects automatically at each call site (just as `&` propagates state) without repeating bare `@` or `@fn` on the outer arrow, while effects handled locally inside the function (e.g. `fn f(cb: fn() @Clock @ -> T) -> T`) are discharged from the caller; named functions with open-effect callback parameters require direct application (`E0534` as first-class values; wrap in a closure or declare an explicit `<@E>` row parameter instead).

When multiple callbacks, stored types, first-class higher-order values, or `eff` declarations must share or return the same polymorphic effect row, declare an explicit flat idempotent effect row parameter `<@E>` (or direct-only `<@E: fn>`): `@` is syntactic sugar for an anonymous `<@E>`, and `@fn` is syntactic sugar for `<@E: fn>`. Underlying effects, state obligations, and provenance remain tracked through bindings, records, collections, and interfaces (`K-IFACE`) and are charged at every call site.

Access modes remain orthogonal to `@`/`@fn`/`&`/`@&`: immutable fields/bindings forbid `&up` (`E0535`) while admitting any `@Eff`; mutable `&up` closures require `mut`/`^mut`/`M`/`via` storage; linear `ctl(...)` continuations are mode-free (`E0402`/`E0532`) and live in plain mode-free bindings, records, sums, arrays, and maps (`[]ctl(...)`, `[K: ctl(...)]`, `.{ k: ctl(...) }`).

```ril
type PureFn   = fn(int) -> int             -- Closed empty effects, closed pure state
type IoFn     = fn(str) @io -> ()          -- Closed {io}, closed pure state
type ReadObs  = fn() &up(ref) -> int       -- Pure effects, read-only closure env (invocable via ref)
type MutStep  = fn() &up -> int            -- Pure effects, mutable closure env (requires mut/^mut path)
type ContStep = ctl(int) -> str            -- Linear must-consume delimited continuation from 'with ctl'
type AnyEff   = fn() @ -> ()               -- Open effect set (may include ctl), closed pure state
type DirectCb = fn() @fn -> ()             -- Open direct-only effect set (forbids ctl), closed pure state
type AnyState = fn() & -> ()               -- Closed empty effects, open state/provenance
type AnyCall  = fn() @& -> ()              -- Open effects and open state/provenance

-- Open '@&' tracks underlying effects & state across calls without repeating '@' on the outer arrow:
fn call_open(via f: fn() @& -> int) -> int { f() }

-- Explicit effect row variable '<@E>' correlates multiple callbacks and returned closures:
fn compose<A, B, C, @E>(f: fn(A) @E -> B, g: fn(B) @E -> C) &capture -> fn(A) @E -> C {
    \x -> g(f(x))
}

fn test_callables() -> () {
    let mut count = [0]
    let ^mut inc = \-> { Array::push(mut count, 1); len(ref count) }
    assert(call_open(^mut inc) == 2)
    let h = compose(\x: int -> x + 1, \y: int -> y * 2)
    assert(h(5) == 12)
}
test_callables()
```

| Callable annotation | Effects (`@`) | State & provenance (`&`) |
| :--- | :--- | :--- |
| *(omitted)* | Closed empty (`@()`) | Closed pure (reusable via immutable access) |
| `@io` | Closed `{io}` | Closed pure |
| `&up(ref)` | Closed empty | Read-only closure env (invoked via `ref`; pure callables matching `&up(ref)` stay immutable) |
| `&up` | Closed empty | Mutable/abstract closure env (requires `mut`/`^mut` path, `E0520`) |
| `ctl(...)` | Closed empty | Mode-free linear must-consume one-shot continuation from `with ctl` (`E0625` if unconsumed; discharged by `k(...)` or `Ctl::unwind(k)`; forbids `mut`/`ref`/`^mut`/`new`/`var`, `clone`, `derive`, `==`, and closure capture) |
| `@` | Open effect set (tracked & charged at call; sugar for anonymous `<@E>`) | Closed pure (live narrowings still reject handler writes, `E0533`) |
| `@fn` | Open direct-only effect set (forbids `ctl`, `E0616`; sugar for `<@E: fn>`) | Closed pure |
| `@E` | Polymorphic flat idempotent effect row parameter (`<@E>` or `<@E: fn>`) | Closed pure (combinable with `&...`) |
| `&` | Closed empty | Open state/provenance set (tracked & charged at call; orthogonal to access mode) |
| `@&` | Open effect set (tracked & charged at call) | Open state/provenance set (tracked & charged at call; orthogonal to access mode) |

#### Callable Compatibility

```ril
type Cell = .{ var v: int }
type Obs  = fn() &up(ref) -> int
type Step = fn() &up -> int

fn read_obs(ref f: Obs) -> int { f() }         -- OK: '&up(ref)' is read-only
fn run_step(mut f: Step) -> int { f() }   -- OK: '&up' invoked through 'mut' path
```

```ril
-- Rejected callable signatures and conversions:
-- fn bad_step(ref f: Step) -> int { f() }     -- Error [E0520]: '&up' requires 'mut' or '^mut' callable path
-- pub fn len(x: int) -> int                   -- Error [E0909]: built-in signature mismatch in prelude
-- fn bad_open() @ -> () {}                    -- Error [E0547]: named definitions cannot declare bare '@', '@fn', or '&' on their outer arrow
-- fn bad_ret(ref a: []int) -> []int { a }     -- Error [E0544]: missing 'ref(a)' return mode annotation
-- fn bad_new_omit() -> []int { [1, 2] }       -- Error [E0544]: missing 'new' return mode annotation
-- let pure_cb: fn() -> () = \-> Io::println("hi") -- Error [E0534]: '@Io::Ops' incompatible with pure 'fn() -> ()'
-- let mode_cb: fn([]int) -> () = \mut xs: []int -> Array::push(mut xs, 1) -- Error [E0407]: mode 'mut' vs plain
-- let idle_cb = \mut _xs: []int -> ()         -- Error [E0527]: wildcard does not waive 'mut' use
```

Under `MatchCallable`, a callable of actual signature $C_{\text{act}}$ matches expected `CallableType` $C_{\text{exp}}$ (`E0534` on signature/return-mode mismatch, `E0407` on parameter mode mismatch, `E0616` on `ctl` effect into `@fn` or `<@E: fn>`) iff:
1. **Types & modes**: Parameter count matches (`E0314`), parameter types are contravariant, return type is covariant, concrete parameter modes match (`E0407`; `mut`/`^mut` definitions still satisfy `E0527`), and return modes/sources satisfy $C_{\text{exp}}$ (`E0534`; a caller's plain `-> T` target may receive a freezable `-> new T` result).
2. **Effects**: Every effect in $C_{\text{act}}$ appears in $C_{\text{exp}}$ (or is covered by an `@SupEff` spread in $C_{\text{exp}}$, unified into an effect row parameter `<@E>`, or permitted by open `@` / `@fn` / `@&`). Pure-spread composite effects (declaring only `..SubEff` spreads and no direct operations) expand into their constituent leaf effects so chained partial handlers discharge subsets cleanly.
3. **State & captures**: Every non-pure state/capture obligation in $C_{\text{act}}$ is permitted by $C_{\text{exp}}$ (`&` / `@&` opens state obligations):
   - `&up(ref)` admits pure or read-only observer closures callable via `ref`.
   - `&up` admits mutable closure environments; invoking an `&up` callable requires a `mut` or `^mut` path and exercises the callable's writable authority (`E0527`).
   - `ctl(...)` matches only `ctl(...)` continuations (never ordinary `fn(...)`), with the same contravariant parameter, covariant return, effect/state bounding, and direct-root invocation rules (`k(...)` consumes `k`, `E0549` on reuse; projected `(rec.k)()` fails `E0548`).
   - Pure module constants and pure immutable captures reduce to empty state; return-source relations remain checked.

```ebnf
CallableType        ::= ( "fn" | "ctl" ) "(" [ ParameterTypeList ] ")" [ CallableAnnot ] "->" ReturnType
ParameterTypeList   ::= ParameterTypeItem { "," ParameterTypeItem } [ "," ]
ParameterTypeItem   ::= [ ParameterMode ] ( ValueName ( ":" TypeExpression { StaticProof } | StaticProof { StaticProof } ) | TypeExpression { StaticProof } )
CallableAnnot       ::= "@&"
                      | EffectAnnot [ "@" | "@fn" ] [ CallableStateAnnot ]
                      | ( "@" | "@fn" ) [ CallableStateAnnot ]
                      | CallableStateAnnot
CallableStateAnnot  ::= "&" | ClosedCallableState
ClosedCallableState ::= CallableStateClause { CallableStateClause }
CallableStateClause ::= "&up" | "&up(" "ref" ")" | "&^mut" | "&capture" | ReturnDependencyGroup
```

### Anonymous Functions, Trailing Closures, and Projection Accessors

Anonymous closures (`\... -> ...`) and shorthand projection accessors (`\.field`, `\?.field`) attach cleanly as trailing arguments after `(...)` or directly after a callee:

```ril
type Dept = .{ name: str, code: (str, int) }
type Org  = .{ title: str, dept: ?Dept }

fn with_tx<T>(mut log: []str, via body: fn(mut []str) @& -> !<T, str>) -> new !<T, str> {
    Array::push(mut log, "begin")
    let out = body(mut log)?
    Array::push(mut log, "commit")
    Ok(out)
}

fn test_closures_and_accessors() -> new !<int, str> {
    let orgs = [
        Org.{ title: "Core", dept: Some(Dept.{ name: "Infra", code: ("INF", 10) }) },
        Org.{ title: "Labs", dept: None },
    ]
    assert((orgs |> Array::map \.title) == ["Core", "Labs"])
    assert((orgs |> Array::map \.dept?.code.1) == [Some(10), None])
    assert(([1, 2, 3] |> Array::map \x -> { x * 2 } |> Array::filter \x -> { x > 2 }) == [4, 6])

    let mut log: []str = []
    let code = log |> mut with_tx \mut entries -> {
        Array::push(mut entries, "insert")
        Ok(200)
    }?
    assert(log == ["begin", "insert", "commit"])
    Ok(code)
}
assert(test_closures_and_accessors() == Ok(200))
```

- **Closure Body Termination**: When `{` immediately follows `->`, `AnonFnBody` parses as a self-delimited `Block` ending at `}`; non-block bodies parse as `Expression`.
- **Trailing Closures**: A `CallExpr` or `PipelineStep` may pass its final callable argument as a trailing `AnonFnExpr` or `AccessorExpr` after `(...)`—or omit `()` when no other arguments remain (`Panic::recover \-> { ... }`, `Fs::with_memory(files) \-> { ... }`). Postfix `?` and outer `|>` attach directly after a block-bodied trailing closure.
- **Shorthand Projection Accessors (`\.field`, `\.0`, `\?.field`)**: Desugar to unary pure closures (`\x -> x.field`, `\x -> x.0`, `\x -> x?.field`) over records and tuples (`E0336` unknown field, `E0312` tuple index out of bounds, `E0337` on sums, collections, or primitives). Any `?.` segment lifts the result to `?T`.

```ebnf
AnonFnExpr    ::= "\" [ AnonParams ] [ EffectAnnot ] [ StateAnnot ] "->" AnonFnBody
AnonFnBody    ::= Block | Expression
AnonParams    ::= AnonParam { "," AnonParam } [ "," ]
AnonParam     ::= MetaParam
                | [ ParameterMode ] UnmodifiedPattern [ ":" TypeExpression ] [ "=" Expression ]
AccessorExpr  ::= "\" AccessorNav AccessorField { AccessorNav AccessorField }
AccessorNav   ::= "." | "?."
AccessorField ::= FieldLabel | TupleIndex
```

### Closures and Lexical Environments

Closures infer captures from body uses while preserving each retained source's concrete mode and provenance:

```ril
type CounterCell = .{ var value: int }
type Step = fn() &up -> int

fn make_adder(k: int) &capture -> new fn(int) -> int { \x -> x + k }

fn make_counter(^mut cell: CounterCell) &capture &^mut &return(^mut cell) -> new Step {
    \-> {
        cell.value += 1
        cell.value
    }
}

fn test_counter() -> () {
    let add5 = make_adder(5)
    let mut c = CounterCell.{ value: 0 }
    let ^mut step = make_counter(^mut c)
    assert(add5(3) == 8 && step() == 1 && step() == 2 && c.value == 2)
}
test_counter()
```

- **Factory `&capture` (`E0510`)**: Returning or storing a newly created closure (or escaping `ctl(...)` continuation) that captures any enclosing runtime local or parameter requires `&capture` on the enclosing named `fn`. Closures never implicitly capture enclosing `with` handlers; all invoked `@Eff` effects remain in the closure's signature and dispatch dynamically on the caller's stack.
- **Local writable captures (`E0510`)**: Binding a newly created closure that captures an outer `let mut` local in writable mode into a local variable creates a second writer alongside that local and requires explicit `let ^mut` (inline non-stored callbacks such as `derive` arguments or a single `with` arm hold scoped access directly).
- **Callable targets**: Pure immutable captures still match pure `fn(...) -> ...` targets; live `ref` observer closures match `&up(ref)`; mutable closures match `&up`. Closures cannot capture linear `ctl(...)` continuations (`E0625`).

---

## Access Modes, State, and Provenance

### Complete Provenance and Required Annotations

Access modes, sources, state clauses, captures, and effects are static judgments verified modularly across call boundaries with no runtime representation. Named functions spell their minimal `@Eff` and non-pure state/provenance clauses (`&^mut`, `&capture`, `&up(...)`, `&return(...)`); anonymous closures infer them automatically.

### Deep Immutability

Plain `let`, `var`, plain parameters, and plain collection elements hold **deeply immutable snapshots**: no surviving writable alias (`mut` / `^mut`) or live `ref` view may reach the stored graph (`E0535`). On a frozen snapshot, declared `var`/`mut`/`ref` member modes stay inactive (`E0520` on write).

```ril
type Cell = .{ var count: int }
let mut live = Cell.{ count: 1 }
-- let bad_snap = live                 -- Error [E0535]: 'live' has surviving write authority
let snap = clone(ref live)             -- OK: isolated snapshot frozen into 'let'
let mut copy = clone(snap)             -- OK: 'clone' returns isolated 'new Cell'
copy.count = 99
assert(live.count == 1 && snap.count == 1 && copy.count == 99)

let ^mut shared = live
let mut holder = .{ ^mut cb: \-> { shared.count += 1; shared.count } }
-- let mut bad_holder = .{ mut cb: \-> { shared.count += 1; shared.count } } -- Error [E0510]: retains '^mut'
assert((holder.cb)() == 2)
-- let _ = clone(ref holder)           -- Error [E0530]: cannot clone mutable closure authority
```

- **`clone(value)` / `clone(ref live)`**: Deep-copies a `SharedObject` graph (preserving internal aliases and cycles) into an isolated `new T`.
- **Clonability restrictions**: Fails `E0301` on value-type or callable roots and on graphs containing `ctl(...)` continuations or `Derived<T>`. A contained reusable callable copies with its immutable captures; a contained callable with a live capture fails `E0530`.

### New-Qualified Locals and Mode-Preserving Reception

```ril
type Buffer = .{ mut items: []int }
type Cell = .{ var v: int }

fn build_buffer() -> new Buffer {
    let mut b = Buffer.{ items: [] }
    b.items |> mut Array::push(1)
    b                                  -- Exiting-scope promotion: local write stays local, returns 'new Buffer'
}
fn touch_and_keep(mut r: .{ var hits: int, ^mut c: Cell }) -> ^mut(r) Cell {
    r.hits += 1
    r.c
} -- '^mut' member stays shared through 'mut' param

let mut b1 = build_buffer()
b1.items |> mut Array::push(2)
assert(len(ref b1.items) == 2)

let mut b2: Buffer = {
    let mut staged = Buffer.{ items: [10] }
    staged.items |> mut Array::push(20)
    staged                             -- Block tail promotes 'staged' to unbound 'new Buffer'
}
b2.items |> mut Array::push(30)
assert(len(ref b2.items) == 3)

let mut c0 = Cell.{ v: 1 }
var ^mut slot = Cell.{ v: 0 }          -- Fresh 'new' init still requires a reachable shared replacement
slot = ^mut c0
slot.v += 4
assert(c0.v == 5)

-- fn bad_mid_scope() -> () { let mut x = Cell.{ v: 1 }; let mut y = x } -- Error [E0510]: mid-scope alias requires '^mut'
-- fn bad_var_exit() -> new Cell { var mut c = Cell.{ v: 1 }; c = Cell.{ v: 2 }; c } -- Error [E0546]: 'var mut' cannot promote
-- fn bad_share(mut c: Cell) -> ^mut(c) Cell { c } -- Error [E0528]: call-scoped 'mut' cannot create '^mut'
```

- **Pure `new` & exiting-scope promotion**: `new` designates an unbound freshly constructed `SharedObject` graph (constructors, `clone`, `-> new` calls, `new` parameters). At the tail of a block or `return` expression, a pinned `let mut` local (or `new` parameter) declared in that exiting scope whose `new` subgraphs have no surviving outside aliases automatically promotes to unbound `new` — both directly (`b`, `return b`) and inside passive exit constructors (`Ok(b)`, `Some(b)`, `.{ buf: b }`, `[b]`, `(a, b)`, `Wrap::(b)`), provided sibling arguments do not overlap (`E0510`).
- **Mid-scope bindings**: Mid-scope `new` handoff does not exist; binding a second writable handle to an existing live local requires explicit `let ^mut` (`E0510`). Reassignable `var mut` locals never promote to `new` (`E0546`).
- **Return & local reception**: Named `fn`s returning a `new` `SharedObject` declare `-> new T` (`E0544`).
- **Call-scoped `mut` vs. `^mut` members**: A `mut` parameter forwards to nested `mut` arguments, cannot create shared `^mut` storage (`E0528`), and preserves the shared mode of any existing `^mut` member reached through it.
- **`var ^mut` from `new`**: Initializing `var ^mut` with a `new` object (or applying `^mut` to one) still requires receiving an existing writer on a reachable replacement (`E0527`).

### Reachable Authority Use

Every declared mutable slot, writable binding, shared-authority marker, and mutable parameter must have a statically reachable use after literal dead-branch pruning (`E0527: UnusedAuthorityError`).
- Code after `never` transfers, literal `if false`, and circular recursive self-forwarding do not count; `meta let` platform branches remain checked.

| Declared authority | Required reachable use (`E0527` when absent) |
| :--- | :--- |
| `var x` / `var ref x` | Reachable slot replacement (`x = ...` or compound assignment) |
| `let mut x` / `mut p` parameter | Reachable interior write or `mut`/`^mut` forwarding to a non-circular writer |
| `var mut x` | Both reachable slot replacement and reachable writable use |
| `let ^mut x` | Both shared writable reception and reachable writable use |
| `var ^mut x` | Reachable slot replacement, shared writable reception, and reachable writable use |
| `^mut p` parameter / handler binder | Surviving writable retention beyond call/arm scope (root `-> ^mut(p)`, `&return(^mut p)`, `&^mut` store, or `&capture`; mutating `p` alone without retention fails `E0527`) |
| `^mut expr` sharing marker | Target requires shared writable authority (`let ref r = ^mut src` fails `E0527`) |
| Contextual callback `_` / `_name` | Named `fn` and standalone closures enforce `E0527` on `_`/`_name`; an `AnonFnExpr` checked directly against an expected `CallableType` (`derive \mut _d -> ()`, `run_hook(mut c) \mut _ -> ()`, `with Eff::op = \mut _ -> ...`) exempts `_`/`_name` |

Declared record/collection member schemas (`type Box = .{ var count: int }`) carry no independent `E0527` obligation.

```ril
type Cell = .{ var count: int }

fn run_hook(mut cell: Cell, hook: fn(mut Cell) -> ()) -> () { hook(mut cell) }
fn keep(^mut cell: Cell) -> ^mut(cell) Cell { cell }

let mut c = Cell.{ count: 5 }
run_hook(mut c) \mut _ -> ()                   -- OK: contextual callback '_' exempt from E0527
let ^mut kept = keep(^mut c)
kept.count += 1
assert(c.count == 6)
-- var idle = 1                                -- Error [E0527]: 'var' never reassigned on any reachable path
-- fn read_only(mut x: Cell) -> int { x.count } -- Error [E0527]: 'mut' parameter has no writable use
-- fn temp_only(^mut x: Cell) -> () { x.count += 1 } -- Error [E0527]: '^mut' parameter is never retained
-- fn loop_mut(mut x: Cell) -> () { loop_mut(mut x) }     -- Error [E0527]: circular recursive forwarding
-- let ^mut unshared = Cell.{ count: 0 }; unshared.count += 1 -- Error [E0527]: unshared root needs 'let mut', not '^mut'
-- let ref bad_mark = ^mut c                   -- Error [E0527]: redundant '^mut' marker for 'ref' target
```

### Local State Containment, Parameter Mutation, and Sharing

```ril
type Node = .{ var val: int }
fn reset_node(new c: Node) -> int {
    c.val = 0                              -- OK: write to 'new' subgraph stays local
    c.val
}
fn bump_shelf(new s: .{ mut rows: [^mut]Node }) -> () {
    if len(ref s.rows) > 0 { s.rows[0].val += 1 } -- OK: mutates caller-surviving '^mut' constituent
}
assert(reset_node(Node.{ val: 9 }) == 0)
-- fn dup_share(^mut c: Node) &^mut -> ^mut(c) Node { c }      -- Error [E0529]
```

- **Local Containment**: Writes and `^mut` sharing confined to non-escaping local `var` / `let mut` allocations—and writes confined to the `new` subgraphs of a `new` parameter—stay local; the function remains outwardly pure.
- **Parameter Mutation**: Mutating a parameter is declared directly by its `mut` / `^mut` parameter mode (`E0527` requires reachable writable use on `mut` parameters).
- **`&^mut` (`E0510`)**: Required when a `^mut` parameter (or locally allocated shared root) is retained into another parameter, escaping closure environment, or escaping non-root structure (root `-> ^mut(x) T` already accounts for its own retention).
- **`&capture` (`E0510`)**: Required when a named `fn` returns or stores a newly created closure environment or escaping `ctl(...)` continuation capturing any enclosing runtime local or parameter (module/`sub` constants need zero `&capture`).
- **Contained Immutable Sources**: `&return(x)` adds no state effect and remains part of the return provenance.
- **Minimal Annotations (`E0529: ExcessiveStateAnnotationError`)**: Named `fn` declarations must not spell `&^mut`, `&capture`, `&up(...)`, or `&return(...)` clauses not actually exercised by the body (including redundant `&^mut` alongside bare root `-> ^mut(x) T`).

### State Groups and Captured Layers

Block-local named `fn` declarations in `BlockWhereClause` spell `&up(...)` for captured outer **live** bindings (`var`, `ref`, `mut`, `^mut`, `via`, or bindings containing live authority). Reading outer pure immutable `let` bindings and module/`sub` constants requires no `&up(...)` annotation (declaring `&up` on a pure immutable `let` fails `E0529`):

```ril
let global_factor = 3                  -- Pure module constant

fn scale_all(xs: []int, offset: int) -> new []int {
    var total = 0
    let mut out: []int = []
    recur 0..len(xs) as i..n {
        if i < n {
            let scaled = transform(xs[i])
            add_total(scaled)
            Array::push(mut out, scaled)
            recur((i + 1)..n)
        }
    }
    assert(total == 17)
    out
where
    fn transform(x: int) -> int {
        x * global_factor + offset     -- Pure module constant and immutable outer 'let' need no '&up'
    }
    fn add_total(n: int) &up(var total) -> () {
        total += n                     -- Reassigning outer 'var' spells '&up(var total)'
    }
    -- fn bad_up(x: int) &up(ghost) -> int { x }      -- Error [E0538]: unknown outer source 'ghost' in '&up(...)'
    -- fn idle_up(x: int) &up(offset) -> int { x }    -- Error [E0529]: '&up(offset)' is redundant for immutable 'let'
}
assert(scale_all([1, 2], 4) == [7, 10])
```

- **Local capture forms (`&up(...)`, `E0538`, `E0529`)**: List captured outer live bindings with their mode: `&up(limit)` (`var` read), `&up(var acc)` (`var` reassignment), `&up(ref view)`, `&up(mut buf)`, `&up(^mut shared)`. Empty `&up()`/`&return()` or malformed groups fail `E0538`; unused items or pure immutable outer `let` bindings in `&up(...)` fail `E0529`. Returning or storing a local `where` helper that captures any enclosing runtime local still requires `&capture` on the enclosing function (`E0510`).
- **Module & `sub` constants (`E0906`)**: Module-level and `sub`-level functions never carry `&up(...)` because top-level forbids mutable or live state (`E0906`) and reading pure `let` / `meta let` constants requires no state annotation.

```ebnf
StateAnnot            ::= StateClause { StateClause }
StateClause           ::= "&^mut"
                        | "&capture"
                        | CapturedStateGroup
                        | ReturnDependencyGroup
CapturedStateGroup    ::= "&up(" StateItemList ")"
StateItemList         ::= StateItem { "," StateItem } [ "," ]
StateItem             ::= [ StateMode ] ValueName
StateMode             ::= "var" [ "mut" | "^mut" | "ref" ]
                        | "mut" | "^mut" | "ref"
ReturnDependencyGroup ::= "&return(" ReturnDependencyList ")"
ReturnDependencyList  ::= ReturnDependency { "," ReturnDependency } [ "," ]
ReturnDependency      ::= [ "ref" | "^mut" ] QualifiedName
```

### Exclusivity and Authority-Escalation Matrix

At every call and assignment, Ril checks potentially overlapping mutable/live source sets (immutable snapshots carry zero live sources). Concrete access modes match exactly (`^mut` arguments and elements require `^mut` targets); source-overlap checks do not relax mode matching.

```ril
type Box = .{ var n: int }
eff Tick { fn step() -> () }

fn swap_add(mut a: Box, mut b: Box) -> () { a.n += b.n; b.n += 1 }
fn observe_mut(mut a: Box, ref b: Box) -> int { a.n += 1; b.n }
fn bump(mut a: Box) -> () { a.n += 1 }
fn bump_eff(mut a: Box) @Tick -> () { Tick::step(); a.n += 1 }
fn pair_shared(^mut a: Box, ^mut b: Box) &^mut &return(^mut a, ^mut b) -> new [^mut; 2]Box {
    bump(mut a)                            -- OK: nested 'mut' call has no overlapping live participants
    [^mut a, ^mut b]
}
fn take_shared(mut a: Box, new xs: [^mut]Box) -> int {
    a.n += 1
    if len(ref xs) > 0 {
        xs[0].n += a.n
        xs[0].n
    } else {
        a.n
    }
}

fn test_exclusivity() -> () {
    let mut x = Box.{ n: 1 }
    let mut both = pair_shared(^mut x, ^mut x) -- OK: two '^mut' params may alias the same source
    both[0].n += 1
    assert(x.n == 3)

    -- swap_add(mut x, mut x)              -- Error [E0523]: overlapping mut-mut sources
    -- let _ = take_shared(mut x, [^mut x]) -- Error [E0523]: 'mut' overlaps 'new' carrying '^mut x'
    -- let _ = observe_mut(mut x, ref x)   -- Error [E0524]: overlapping mut-ref hazard
    -- fn bad_downgrade(^mut b: Box) @Tick &^mut -> ^mut(b) Box { bump_eff(mut b); b } -- Error [E0523]: '^mut' downgrade across '@Tick'
    -- let mut bad_elems: [mut]Box = [Box.{ n: 1 }] |> \xs: []Box -> xs -- Error [E0522]: container element mode escalation

    let snap = Box.{ n: 7 }
    let mut left: []Box = [snap]
    let mut right: []Box = [snap]
    Array::push(mut left, snap)
    Array::push(mut right, snap)           -- OK: shared immutable snapshot has zero live sources
    let mut y = Box.{ n: 3 }
    assert(len(ref left) == 2 && take_shared(mut x, [^mut y]) == 8 && y.n == 8)
    let mut items = [1, 2, 3]
    Array::push(mut items, 4)
}
test_exclusivity()
```

- **Shared `^mut` aliasing & captures**: Two `^mut` parameters (or a `^mut` capture and `^mut` parameter) may alias the same entry object; each still requires retention (`E0527`), and passing one as a nested `mut` requires no overlapping live arguments or captures (`E0523`/`E0524`). A read-only capture checks overlap with writable parameters at the enclosing call boundary.
- **Container vs. member `mut` & disjoint element indexing**: Passing a container as `mut` preserves the mode of an existing `^mut` member; passing that member directly as `mut` requires exclusive access to its reachable writers during the call. At a call site passing two `mut` element projections `mut xs[i]` and `mut xs[j]` of the same exclusive `mut` array with `Mode::Mut` elements (`[mut]T`) and no enclosing `^mut` boundary, region overlap (`E0523`) is discharged whenever the solver proves `i != j` (`std/array` wraps this as `Array::with_pair_mut(mut xs, i, j, \mut a, mut b -> ...)`).

| Violation | Diagnostic |
| :--- | :---: |
| Writing through immutable or `ref` access, or binding immutable/`ref` data as `mut`/`^mut` | `E0520` |
| Destructuring pattern requesting `mut`/`^mut` from an immutable/`ref` subject or immutable field | `E0521` |
| Upgrading existing immutable/`ref`/`^mut` container or sum constituents to unshared `[mut]`/`mut` modes | `E0522` |
| Overlapping `mut` with `mut`, `^mut`, `new` (carrying `^mut` sources), or an active `with` write hold; or downgrading `^mut` to call-scoped `mut` across unhandled `ctl`, open `@`, or unhandled `@Eff` | `E0523` |
| Overlapping `mut` with `ref`, plain observation, `new` (carrying `ref` sources), or an active `with` hold; or downgrading `^mut` to call-scoped `ref` across unhandled `ctl`, open `@`, or unhandled `@Eff` | `E0524` |
| Returning `mut` / `^mut` / `new` authority from immutable/`ref` or call-scoped `mut` sources | `E0528` |

### Access Mode Inference with via and infer

`via` binds static access-mode parameters over parameter or member schemas; `-> infer T` derives the return mode (`plain`, `ref(...)`, `^mut(...)`, `new`) and `&return(...)` provenance while keeping `T` explicit.

```ril
type Cell = .{ var count: int }

fn relay<T>(via item: T) -> infer T {
    let via local = item
    local
}

let plain = relay(Cell.{ count: 1 })
let mut live = Cell.{ count: 2 }
let ref view = relay(ref live)
assert(view.count == 2)
live.count = 3
let mut fresh = relay(Cell.{ count: 12 })
fresh.count += 1
assert(plain.count == 1 && live.count == 3 && fresh.count == 13)
-- fn bad_infer(x: Cell) -> infer Cell { x }    -- Error [E0412]: 'infer' requires 'via' parameter
-- fn bad_scalar(via n: int) -> int { n }       -- Error [E0550]: redundant 'via' on value type 'int'
```

- Named callables writing `-> infer T` require an explicit `via` parameter (root `via x: U` or composite `[via]U` / `[K: via V]` / `.{ via f: U }`) in their own parameter list (`E0412`).
- In a `CallableType` parameter (`via cb: fn(...) ... -> infer T` or `cb: fn(via A) ... -> infer T`) or closure inside a `via` template, `-> infer T` and `let via` bind to the callable's own or enclosing `via` parameter (`E0412` if none is in scope).

#### Member Modes and Implicit Schema Parameters

`via` in composite parameter schemas (`[via]T`, `[K: via V]`, `.{ via item: T }`) binds an implicit member-mode parameter from the caller's schema:

```ril
type Cell = .{ var v: int }
fn first_val(via xs: [via]Cell) -> int {
    if len(xs) > 0 { xs[0].v } else { 0 }
}

let snap: []Cell = [Cell.{ v: 1 }]
let mut live: [mut]Cell = [Cell.{ v: 2 }]
live[0].v += 1
assert(first_val(snap) == 1 && first_val(ref live) == 3)

-- 'new' reception chooses access modes for 'new' subgraphs without synthesizing 'var':
let mut editable: [mut]Cell = [Cell.{ v: 10 }]
editable[0].v += 5
assert(editable[0].v == 15)
-- let mut bad_var: .{ var x: int } = .{ x: 1 } -- Error [E0357]: 'var' is not synthesized on anonymous record
```

- Concrete member/element modes match supplied modes exactly (`E0357`). `new`-qualified reception selects access modes (`plain`, `mut`, `^mut`, `ref`, with `ref` slots requiring explicit `ref` expressions) for `new` subgraphs while existing-source modes stay fixed.

#### Inference Domains and Signature Completion

A `via` axis ranges over `{plain, ref, mut, ^mut, new}` compatible with `T` and all body uses. With multiple `via` parameters, the inferred domain consists of valid **joint** mode assignments:

```ril
type Cell = .{ var v: int }
fn bump_and_read(mut a: Cell, ref b: Cell) -> int {
    a.v += 1
    a.v + b.v
}

-- Passing 'a' as 'mut' and 'b' as 'ref' excludes the joint assignment (^mut, ^mut):
fn step_pair(via a: Cell, via b: Cell) -> int {
    bump_and_read(mut a, ref b)
}

let mut c1 = Cell.{ v: 1 }
let c2 = Cell.{ v: 10 }
assert(step_pair(mut c1, c2) == 12)
-- let ^mut s1 = c1; let ^mut s2 = c1; let _ = step_pair(^mut s1, ^mut s2) -- Error [E0524]: (^mut, ^mut) excluded
-- fn bad_single(via c: Cell) -> int { let _snap: Cell = c; 0 }             -- Error [E0550]: single-mode 'via'
```

- **Redundant `via` (`E0550`)**: Concrete value types (`via n: int`, `[via]int`, `<T: int | f64>(via x: T)`), unused `via` parameters (except contextual callback `_`/`_name`), and `via` axes constrained to fewer than 2 distinct modes fail `E0550`.
- **Snapshot & member reception**: Using a `via` path as an immutable snapshot or passing a projected member (including to `derive`) restricts the domain to assignments permitting that reception.
- **Non-aliasing `via` inference**: When a proof or bounds check inside a `via` function relies on a `via` container parameter's length surviving across an open `@&` callback or `^mut` write, the compiler automatically constrains that `via` axis to exclude `^mut` (`Plain`/`New`/`Ref`/`Mut` remain accepted, rejecting `^mut` callers with `E0520`).
- **Implied clauses**: `&^mut` and `&return` clauses implied solely by `via` instantiations are recorded in the template interface without redundant header clauses.

#### Preserving Reception and Forwarding

Within a `via` template, `let via` (and `if let via` / `let ... else via` / `match via`) preserves the instantiated mode and `new`/existing provenance of a `via`-dependent expression (`E0550` on fixed-mode expressions or zero-binder patterns like `let via _ = ...`):

```ril
type Box = .{ var v: int }
fn forward_box(via b: Box) -> infer Box {
    let via copy = b
    copy
}
fn read_mut(ref b: Box) -> int { b.v }

let mut live = Box.{ v: 4 }
let ref r = forward_box(ref live)
assert(read_mut(ref r) == 4)                    -- Concrete non-'via' calls still require explicit markers (E0405)
live.v = 7
assert(live.v == 7)
```

#### Lexical Mode Templates and Closures

Closures inside a `via` function specialize their captured schemas and `-> infer` returns per outer mode instantiation while enforcing standard capture, confinement, and exiting-scope `new` promotion rules:

```ril
type Box = .{ var v: int }
fn run_with<R>(via b: Box, f: fn(via Box) @& -> infer R) -> infer R {
    let via local = b
    f(local)
}
let snap = Box.{ v: 5 }
let mut live = Box.{ v: 6 }
assert(run_with(snap, \via x -> x.v) == 5 && run_with(ref live, \via x -> x.v) == 6)
live.v = 7
assert(live.v == 7)
```

#### Inferred Interfaces and Callable Families

In higher-order parameter types, `fn(via T) @& -> infer R` opens mode polymorphism independently of `@&` effect/state openness.
- A callable invoking a `via` callback records which joint mode offers occur together; any supplied callback must accept every offered assignment. At a higher-order call site expecting `fn(via T) ...`, a concrete function or closure (e.g. `fn(T) -> R` or `fn(ref T) -> R`) is accepted when its concrete parameter modes cover every offered mode at that call site (`E0520` otherwise; first-class callable values and container elements still require matching `via` signatures, `E0407`).
- Exported `via` interfaces retain normalized mode-to-signature summaries; restricting accepted modes, offering new incompatible callback combinations, or weakening result guarantees against a published baseline fails `E0552`.

### Functional Updates via Derive

`derive(base, \mut d -> { ... })` (typically piped as `base |> derive \mut d -> { ... }`) applies path-targeted updates to an immutable `SharedObject` snapshot and returns an updated snapshot while leaving `base` unchanged:

```ril
type Profile = .{ email: str, tags: []str }
type Account = .{ id: int, profile: Profile }

let base = Account.{ id: 1, profile: Profile.{ email: "a@ril.dev", tags: ["core"] } }
let next = base |> derive \mut d -> {
    d.profile.email = "b@ril.dev"
    d.profile.tags |> mut Array::push("admin")
}
assert(base.profile.email == "a@ril.dev" && len(base.profile.tags) == 1)
assert(next.profile.email == "b@ril.dev" && next.profile.tags == ["core", "admin"])

-- 'Derived<T>' paths track replaced subtrees and updated callable contracts without mutating sources:
type Handler = .{ f: fn(int) -> int, tag: str }
let h0 = Handler.{ f: \x -> x + 1, tag: "v1" }
let h1 = h0 |> derive \mut d -> {
    d.f = \x -> x * 10
    d.tag = "v2"
}
assert((h0.f)(3) == 4 && (h1.f)(3) == 30 && h1.tag == "v2")

-- Rejected:
-- let _ = 42 |> derive \mut _d -> ()            -- Error [E0536]: value type 'int' is not a Meta::SharedObject
-- var leak: ?(fn() &up -> str) = None
-- let _ = base |> derive \mut d -> { leak = Some(\-> d.profile.email) } -- Error [E0607]: Derived escapes derive
```

| `derive` rule | Requirement |
| :--- | :--- |
| Root eligibility (`E0536`) | `base` must be an immutable, non-linear `SharedObject` (including accessible nominal types, accessible nominal invariant types and Sigma dependent records with an inline closure re-verified at closure exit (`E0323`; mid-closure draft coercion fails `E0536`), and `sub`/`pkg`-sealed shared-object containers; value types, callables, linear types, sealed invariant types, and live `mut`/`^mut`/`ref` roots fail `E0536`). Both runtime and compile-time (`meta`) `derive` accept inline closures and named updater functions (`meta fn` in static evaluation) |
| `Derived<T>` path operations | Confined `mut Derived<T>` paths permit `d.field = v` (regardless of `var`), tuple-slot updates `d.0 = v`, `d::_` projection on accessible nominal types (`E0308` on `sub`/`pkg`-sealed representations), `match d { Tag(mut p) -> ... }` in-place variant updates, and calling any eligible call-scoped `mut`/`ref` function (including stdlib collections and sealed container methods) |
| `Derived<T>` confinement (`E0607`, `E0616`) | `Derived<T>` handles, derived `ref`/`mut` paths, and capturing closures cannot escape the `derive` closure (`E0607`); outer `ctl` effects are prohibited by `derive`'s `@fn` callback contract (`E0616`; locally handled `ctl` is permitted) |
| Inserted values (`E0535`) | Values assigned to `d` or passed alongside `mut d` to a mutating callee must be deeply immutable or newly allocated inside the `derive` closure and free of surviving outside writers (`E0535`) |
| Fixed shape (`E0336`, `E0312`) | Preserves record fields, tuple arity, and active sum tags of `T`; forwards the `derive` closure's effects and outer state obligations |

```ril
type Bag([]int)
let t2 = (1, "a") |> derive \mut d -> { d.0 = 2 }
let b2 = Bag::([1, 2]) |> derive \mut d -> { d::_ |> mut Array::push(3) }
assert(t2 == (2, "a") && b2::_ == [1, 2, 3])
```

---

## Effects, Continuations, Deferred Cleanup, and Linear Obligations

### Effect Declarations and Handlers

Effects declare two explicit operation kinds dispatched dynamically along the active call stack to the nearest matching `with` handler:
- **`fn` operations (direct)**: Guaranteed call-and-return (zero continuation capture), permitted inside `defer`.
- **`ctl` operations (one-shot algebraic)**: Capture a single-use, linear must-consume delimited continuation (`ctl(...)`) up to the nearest enclosing matching `with` boundary (deep handler semantics).

```ril
eff Clock { fn now_ms() -> int }
eff Log {
    fn info(msg: str) -> ()
    fn warn(msg: str) -> ()
}
eff Yield<T> {
    ctl emit(value: T) -> ()
}
eff Fail<E> {
    ctl raise(err: E) -> never
}

fn fixed_clock() -> int { 1700 }

fn audit_event(name: str) @Clock @Log -> str {
    let ts = Clock::now_ms()
    Log::info("{ts}:{name}")
    "{ts}:{name}"
}

-- Statement-level 'with' governs the remainder of its enclosing block/function:
fn parse_or_default(s: str) -> int {
    with ctl Fail<str>::raise = \_err -> 80
    if s == "" { Fail<str>::raise("empty") }
    8080
}

-- Block-expression 'with { ... }' scopes handlers strictly to its own body:
fn first_three_doubled(xs: []int) -> new []int {
    let mut out: []int = []
    with {
        ctl Yield<int>::emit = \v, k -> {
            out |> mut Array::push(v)
            if len(ref out) < 3 { k() } else { Ctl::unwind(k) }
        }

        let _ = xs |> Array::map \x -> { Yield<int>::emit(x * 2); x }
    }
    out
}

fn test_effects() -> () {
    let mut lines: []str = []
    let mut warns: []str = []
    let ^mut step = \msg: str -> Array::push(mut warns, "warn:{msg}")
    let res = with {
        Clock::now_ms = fixed_clock
        Log::info = \msg -> Array::push(mut lines, msg)
        Log::warn = mut step

        let r = audit_event("login")
        Log::warn("retry")
        r
    }
    assert(res == "1700:login" && lines == ["1700:login"] && warns == ["warn:retry"])
    assert(parse_or_default("") == 80 && first_three_doubled([1, 2, 3, 4]) == [2, 4, 6])
}
test_effects()
```

```ril
-- Pure deterministic custom scheduler using 'with { ... }', mode-free linear 'ctl(...)', and 'defer':
eff Sched {
    ctl yield_now() -> ()
    ctl spawn(work: fn() @Sched -> ()) -> ()
}
type Step {
    Done
    Yielded(ctl() -> new Step)
    Spawned(.{ child: fn() @Sched -> (), cont: ctl() -> new Step })
}
type TaskItem {
    Fresh(fn() @Sched -> ())
    Cont(ctl() -> new Step)
}

fn step_fresh(work: fn() @Sched -> ()) -> new Step {
    with {
        ctl Sched::yield_now = \k -> Step::Yielded(k)
        ctl Sched::spawn     = \child, k -> Step::Spawned(.{
            child,
            cont: k,
        })

        work()
        Step::Done
    }
}

fn run_fifo(entry: fn() @Sched -> ()) -> () {
    let mut ready: []TaskItem = [TaskItem::Fresh(entry)]
    defer {
        recur {
            if let Some(item) = Array::pop_front(mut ready) {
                match item {
                    TaskItem::Cont(k)  -> Ctl::unwind(k)
                    TaskItem::Fresh(_) -> ()
                }
                recur()
            }
        }
    }
    recur {
        if let Some(item) = Array::pop_front(mut ready) {
            let outcome = match item {
                TaskItem::Fresh(f) -> step_fresh(f)
                TaskItem::Cont(k)  -> k()
            }
            match outcome {
                Step::Done -> ()
                Step::Yielded(k) -> Array::push(mut ready, TaskItem::Cont(k))
                Step::Spawned(.{ child, cont }) -> {
                    Array::push(mut ready, TaskItem::Cont(cont))
                    Array::push(mut ready, TaskItem::Fresh(child))
                }
            }
            recur()
        }
    }
}
```

```ril
-- Parent-stack arm dispatch (no self-reentrancy), effect spreading '..SubEff', and generic separation:
eff Base { fn get() -> int }
eff Ext  { ..Base; fn label() -> str }
eff Emit<T> { fn send(v: T) -> () }

fn read_ext() @Ext -> str { "{Ext::label()}={Base::get()}" }

let shadowed = with {
    Base::get = \-> 10
    with {
        Base::get = \-> Base::get() + 5        -- Runs against outer 'with' stack: calls 10, returns 15
        Ext::label = \-> "sum"
        read_ext()
    }
}
assert(shadowed == "sum=15")

let mut ints: []int = []
let mut tags: []str = []
with {
    Emit<int>::send = \v -> Array::push(mut ints, v)
    Emit<str>::send = \v -> Array::push(mut tags, v) -- Distinct instantiation handled independently
    Emit<int>::send(1)
    Emit<str>::send("a")
}
assert(ints == [1] && tags == ["a"])

-- Rejected effect declarations, handler arms, boundaries, and active-hold conflicts:
-- with { Clock::now_ms = fixed_clock }                    -- Error [E0120]: 'with { ... }' requires a body
-- with { Clock::now_ms = \-> 1; Clock::now_ms = \-> 2; () } -- Error [E0622]: duplicate handler arm in single 'with'
-- with Yield::emit = \v, k -> k()                        -- Error [E0623]: 'ctl' op requires 'ctl' arm prefix
-- with ctl Clock::now_ms = fixed_clock                    -- Error [E0623]: 'fn' op forbids 'ctl' arm prefix
-- with Array::push = \_ -> ()                             -- Error [E0621]: module function is not an 'eff' op
-- with Log::warn = step                                   -- Error [E0405]: '&up' variable requires 'mut'/'^mut'
-- eff BadOpen { fn run(cb: fn() @ -> ()) -> () }          -- Error [E0547]: open '@', '&', '@&' prohibited in 'EffectOpDecl'
-- fn bad_eff() @int -> () {}                              -- Error [E0620]: 'int' is not a declared effect label
-- fn bad_sys() @fiber -> () {}                            -- Error [E0620]: '@io' is the sole built-in system effect
-- fn bad_unused() @Clock -> () {}                         -- Error [E0626]: declared '@Clock' is never exercised
```

| Effect / handler aspect | Rule |
| :--- | :--- |
| `with` forms (`E0120`, `E0623`) | **Statement handler `with`** (`with [ctl] Op = [mode] expr`) governs the remaining statements of its enclosing block (prior locals, `defer`s, and outer `with`s stay outside its `with` boundary). **Statement function `with`** (`with handler_expr`, parsed at non-assignment precedence so `with x = 1` fails `E0120`) desugars the remainder of the enclosing block into a trailing zero-argument closure passed to `handler_expr` (`with Io::with_host` -> `Io::with_host(\-> { rest })`; `with Fs::with_memory(files)` -> `Fs::with_memory(files, \-> { rest })`). **Expression `with { ... }`** governs strictly its own body (`E0120` if body omitted). Arm `ctl` prefix must match the op's kind (`E0623`). Arm RHSs evaluate once top-to-bottom in the outer handler environment before all arms activate together (`E0535`/`E0548`/`E0549`) |
| `EffectOpDecl` limits (`E0412`, `E0538`, `E0547`, `E0401`, `E0546`) | Forbids `via`/`infer` (`E0412`), `&up(...)` (`E0538`), and bare open `@`/`@fn`/`&`/`@&` on parameter/return `CallableType`s (`E0547`; explicit effect row parameters `<@E>` declared on `eff` are allowed). `ctl` ops additionally forbid call-scoped `ref`/`mut` parameters and `ref(...)`/`^mut(...)` root returns (`E0401`/`E0546`) |
| Dynamic stack dispatch | Closures and `where`-local `fn`s do not capture outer `with` handlers; all invoked `@Eff` effects remain in their signatures and dispatch dynamically along the active call stack. When `Eff::op(args)` matches handler frame `H`, `H`'s arm runs against `H`'s **parent** stack frame. For `ctl` ops, frames from `H` (inclusive, deep handler) to the `op` call site are captured in `k`; `k(v)` splices that slice onto the resumer's stack |
| `ctl(...)` typing & `Ctl::unwind` (`E0625`, `E0549`, `E0301`) | Within a `with` boundary of answer type `R` (`K-JOIN` of body and `ctl` arms), a `ctl` arm receives mode-free `k` as its final parameter of type `ctl() @E_res [&S_res] -> R` (when `OpRet ≡ ()`) or `ctl(OpRet) @E_res [&S_res] -> R`. Every `ctl(...)` is **must-consume (`E0625`)**, discharged by invoking `k(...)` once (`E0549` on reuse) or calling `Ctl::unwind(k)`. A wildcard `_` continuation parameter runs `Ctl::unwind(k)` before the arm body. `Ctl::unwind(k)` (`E0301` on non-`ctl(...)`) is `no_ctl`, unwinds `k`'s armed `defer`s LIFO, returns `()`, and charges `k`'s residual `&State`, `@io`, and `fn`-op `@Eff` labels |
| Control-flow & escape (`E0707`, `E0528`, `E0510`, `E0604`) | A `ctl`-bearing `with { ... }`, nested-block statement `with ctl`, or nested-block statement `with handler_expr` forbids outer `return`/`recur(...)`/`?` (`E0707`). At a function's top-level block, `return e`/`?` under statement `with ctl` or `with handler_expr` completes that handler boundary with `e`. Inside an arm, `k` participates in overlap checks (`E0523`/`E0524`). If `k` escapes the `with` boundary, outer captures are checked as escaping captures (forbidding unshared `let mut`, call-scoped `mut`, `var`, and `ref`) |
| Arm compatibility (`E0407`, `E0534`, `E0616`) | Deep handler arms run 0..N times and reject `ctl(...)` (`E0534`/`E0549`). A `fn` arm checks against `fn(OpParams) @ &up [Op.StateAnnot] -> Op.ReturnType`, forbidding unhandled outer `ctl` (`E0616`) while keeping parameter modes (`E0407`), return mode, and parameter `&^mut`/`&return(...)` exact (`E0534`). Installing a handler charges its outward `@Eff`, `&^mut`, and `E0527` obligations |
| Spreading & labels (`E0620`–`E0622`, `E0313`, `E0612`, `E0618`, `E0626`) | `..SubEff` splices an accessible `eff` into `SupEff` (`E0620` non-effect, `E0313` cycle, `E0622` conflict); `@SupEff` covers `@SubEff`, spliced ops share identity (`E0622` if handled twice in one `with`), and pure-spread composites expand to their constituent leaf effects when discharged by chained handlers. Generic instantiations (`Emit<int>` vs. `Emit<str>`) are distinct labels. Arms target declared `eff` ops (`E0621` on `fn` or `@io`) without duplicates (`E0622`). Uncovered effects fail `E0612` (block-local `eff` fails `E0618`); declared effects never exercised on any reachable path fail `E0626` |

Leading `mut`/`ref`/`^mut` on an arm RHS parses as `ArgumentMode`, holding block-scoped read/write locks against freezing (`E0535`) and overlapping mutation (`E0523`/`E0524`/`E0537`):

| Arm RHS form | Accepted callables | Active hold & escape rules |
| :--- | :--- | :--- |
| *(omitted)* | Pure/stateless `fn`, `where`-local `fn`, newly constructed `new` reusable callables (`\... -> ...`, factory calls) | Activates holds on `&up(...)` of `where`-local `fn`; rejects bare `&up` variables (`E0405`/`E0520`) |
| `ref expr` | `&up(ref)` read-only observer callable | Establishes a scope-bound read hold |
| `mut path` | Mutable `&up` callable variable/path | Establishes a scope-bound write hold (`E0528`/`E0604` on escape) |
| `^mut path` | Shared writable `&up` callable path | Retains shared write authority (`E0510`/`E0528` on call-scoped `mut`) |

```ebnf
EffectDecl         ::= { MetaAttr } [ Visibility ] "eff" PascalCase [ GenericParams ]
                       "{" [ EffectMemberList ] "}"
EffectMemberList   ::= EffectMember { Separator EffectMember } [ Separator ]
EffectMember       ::= EffectSpread | EffectOpDecl
EffectSpread       ::= ".." TypeReference
EffectOpDecl       ::= { MetaAttr } ( "fn" | "ctl" ) ValueName "(" [ ParameterTypeList ] ")" [ StateAnnot ] "->" ReturnType [ SignatureWhereClause ]
EffectAnnot        ::= EffectClause { EffectClause }
EffectClause       ::= "@" "(" ")" | "@" ( SystemEffect | EffectIdentifier )
SystemEffect       ::= "io"
EffectIdentifier   ::= { "Super" "::" } { PathSegment "::" } PascalCase [ GenericArgs ]
EffectOperationRef ::= { "Super" "::" } { PathSegment "::" } PascalCase [ GenericArgs ] "::" ValueName
WithStatement      ::= "with" ( HandlerArm | Expression )
WithExpression     ::= "with" "{" HandlerArm { Separator HandlerArm } Separator StatementSequence [ BlockWhereClause ] "}"
HandlerArm         ::= [ "ctl" ] EffectOperationRef "=" [ ArgumentMode ] Expression
```

### Built-in System Effect

The prelude predeclares `@io` as the sole lowercase built-in system effect label. Non-effect names after `@` fail `E0620`; targeting `@io` in `with` fails `E0621`.

| System effect | Purpose & handling boundary |
| :--- | :--- |
| `@io` | Host OS boundary effect serviced by the host runtime on `fn main` and bridged into capability effects by stdlib `with_host` handlers (`Io::with_host`, `Fs::with_host`, `Env::with_host`, `Time::with_host`, `Process::with_host`, `Os::with_host`) |

### Deferred Cleanup Statements (`defer`)

`defer ( Block | Expression )` registers a block-scoped cleanup statement evaluated lazily at block exit in strict LIFO order alongside sibling `with` statements:

```ril
use std/io

pub type DbConn(sub .{ var open: bool, mut log: []str })

pub fn flush(mut c: DbConn) @Io::Ops -> () {
    let count = len(ref c.log)
    Array::clear(mut c.log)
    Io::println("flushed {count} queries")
}
pub fn close(mut c: DbConn) @Io::Ops -> () {
    c.open = false
    Io::println("closed")
}
pub fn acquire() @Io::Ops -> new !<DbConn, str> {
    Io::println("connected")
    Ok(DbConn::(.{ open: true, log: [] }))
}

fn run_query() @Io::Ops -> new !<int, str> {
    let mut conn = acquire()?
    defer close(mut conn)              -- Runs last on exit
    defer flush(mut conn)              -- Valid LIFO: flush(mut conn) runs before close(mut conn)
    defer Io::println("query finished") -- Runs first on exit
    conn.log |> mut Array::push("SELECT 1")
    Ok(1)                              -- Evaluates Ok(1) first, then runs defers in LIFO order
}
```

```ril
-- Unified LIFO stack with 'with', and '@fn' direct-only open-effect callback check:
eff Trace { fn log(msg: str) -> () }

fn run_with_cleanup(cb: fn() @fn -> ()) -> new []str {
    let mut events: []str = []
    {
        with Trace::log = \m -> Array::push(mut events, m) -- Above 'defer': covers 'defer' calls
        defer {
            Trace::log("cleanup")
            cb()                                           -- '@fn' forbids ctl callbacks (E0616)
        }
        Trace::log("body")
    }
    events
}
assert(run_with_cleanup(\-> ()) == ["body", "cleanup"])

-- Rejected deferred cleanup cases:
-- defer defer Io::println("x")        -- Error [E0120]: 'defer' is a statement, not an expression
-- defer \-> close(mut conn)           -- Error [E0301]: 'defer' body must have type '()'
-- defer { return 1 }                  -- Error [E0707]: control transfer cannot escape 'defer'
-- defer Yield::emit(1)                -- Error [E0616]: unhandled 'ctl' prohibited inside 'defer'
-- defer panic("fail")                 -- Error [E0627]: panicking operation prohibited inside 'defer'
-- fn bad_loop(k: ctl() -> int) -> () { recur 0..2 as i..n { if i < n { defer Ctl::unwind(k); recur((i + 1)..n) } } } -- Error [E0549]: outer linear 'k' in recur
-- fn missing_io() -> () { let mut c = DbConn::(.{ open: true, log: [] }); defer close(mut c) } -- Error [E0612]
```

| `defer` aspect | Rule |
| :--- | :--- |
| Syntax & type (`E0120`, `E0301`, `E0720`) | Statement only (not an expression); body checks against `()` and must inspect any `Result`. Nested `defer { ...; defer ... }` runs inner `defer`s LIFO when the outer `defer` finishes |
| Registration & evaluation | Flow-sensitively armed when reached (early exits before `defer` skip it); evaluated lazily at exit (observing final `var` values) **after** any block/return/`?` result expression |
| Control flow, effects & panic ban (`E0707`, `E0616`, `E0612`, `E0627`) | Forbids outer `return`/`?`/`recur(...)` (`E0707`), unhandled `ctl` (`E0616`; locally handled `with { ctl ... }` is allowed), and any operation or callee with implicit `@panic` (`E0627: DeferPanicProhibitedError`, statically preventing double-panic abort). Synchronous `@io`, `fn` ops, and `Ctl::unwind(k)` are charged at the `defer` site (`E0612`); invoking an open `@` callback constrains it to `no_ctl` (`E0616`) |
| Provenance & LIFO checking (`E0549`, `E0535`, `E0532`, `E0604`, `E0527`) | Checked in reverse (LIFO) order at every exit edge. Does not lock sequential `ref`/`mut` uses in the body; `defer close(mut conn)` satisfies `E0527`. Once armed, the body and later `defer`s cannot consume a linear `ctl(...)` reserved by `defer` (`E0549`), freeze (`E0535`), escape (`E0604`), share via `^mut` (`E0510`/`E0604`), or reassign a `var mut` slot (`E0532`) |
| Unwinding & `with` stacking | Shares one block LIFO stack with statement `with` (`with` above `defer` covers it). Runs once per reached registration on normal exit, `return`, `recur(...)` iteration tail jump (after evaluating next-iteration arguments and before binding the next state), `?`, panic unwinding, and `Ctl::unwind`. Because `E0627` bans panicking `defer` bodies, cleanup cannot trigger a double-panic abort |

```ebnf
DeferStatement ::= "defer" ( Block | Expression )
```

### Mandatory Inspection of Fallible Results and Must-Consume Linear Values

Every `!<T, E>` (`Result<T, E>`)—including `!<T, E>` parameters—must be inspected before normal scope exit (`E0720`):

```ril
use std/io

fn write_entry(line: str) @Io::Ops -> new !<(), str> {
    Io::println(line)
    Ok()
}
fn handle_log() @Io::Ops -> new !<(), str> {
    write_entry("propagated")?            -- OK: propagated via '?'
    match write_entry("matched") {        -- OK: handled via 'match'
        Ok()   -> ()
        Err(_) -> ()
    }
    let r = write_entry("tested")
    assert(r == Ok())                     -- OK: reached comparison against 'Ok()' inspects Result
    let Ok() = write_entry("guarded") else { return Err("failed") }
    Ok()
}
```

```ril
-- Composite Results, collection exhaustion, and must-consume 'ctl(...)' linear values (E0625):
eff Pause { ctl yield_step() -> () }

fn inspect_all(xs: []!<int, str>) -> int {
    recur 0..len(xs) as i..n, 0 as sum {
        if i < n {
            let v = match xs[i] { Ok(x) -> x; Err(_) -> 0 }
            recur((i + 1)..n, sum + v)
        } else {
            sum
        }
    }
}

fn inspect_nested(opt: ?!<int, str>) -> int {
    match opt {
        Some(Ok(v))  -> v                     -- Tests both Option and contained Result
        Some(Err(_)) -> -1
        None         -> 0
    }
}

fn safe_suspend(k: ctl() -> int) @Pause -> int {
    defer Ctl::unwind(k)                  -- Armed 'defer' protects must-consume 'k' across unhandled 'ctl'
    Pause::yield_step()
    0
}

sub Resources {
    pub linear type File(sub .{ path: str, var written: int })
    pub fn open(p: str) -> new !<File, str> { Ok(File::(.{ path: p, written: 0 })) }
    pub fn path(ref f: File) -> str { f::_.path }
    pub fn write(mut f: File, n: int) -> () { f::_.written = f::_.written + n }
    pub fn close(f: File) -> int { let File::(.{ written, .. }) = f; written }
}

fn scoped_linear_demo() -> new !<str, str> {
    let mut f = Resources::open("log.txt")?
    defer { let _ = Resources::close(f) }     -- Consuming 'defer' discharges 'f' on exit and unwind
    Resources::write(mut f, 16)               -- Call-scoped 'mut' mutates without consuming 'f'
    Ok(Resources::path(ref f))                -- Call-scoped 'ref' observes without consuming 'f'
}

-- Rejected uninspected Results (E0720) and unconsumed linear values (E0625):
-- fn drop_any<T>(_x: T) -> () {}
-- write_entry("dropped")                     -- Error [E0720]: uninspected fallible Result
-- let _ = write_entry("ignored")             -- Error [E0720]: '_' does not inspect Result
-- drop_any(write_entry("generic"))           -- Error [E0720]: unconstrained generic does not inspect Result
-- let _ = Some(write_entry("wrap"))          -- Error [E0720]: wrapped Result discarded uninspected
-- let a = write_entry("x"); let b = write_entry("y"); let _ = (a == b) -- Error [E0720]: non-constructor comparison
-- fn bad_drop_k(_k: ctl() -> int) -> () {}   -- Error [E0625]: unconsumed 'ctl(...)' continuation
-- fn bad_ctl_k(k: ctl() -> int) @Pause -> int { Pause::yield_step(); k() } -- Error [E0625]: live 'k' across unhandled 'ctl'
```

- **Satisfies `E0720`**: Matching `Ok(...)`/`Err(...)` on a reached path, comparing `==`/`!=` against `Ok(...)`/`Err(...)`, propagating (`?`), passing to an explicitly `!<T, E>`-typed parameter, or returning. Each `Result` in a composite or collection carries its own obligation (`?` and `recur(...)` jumps require all live `Result`s to be inspected or returned).
- **Must-consume linear values (`E0625`)**: Mode-free `ctl(...)` continuations, user-defined `linear type` declarations, and any composite or nominal type transitively containing them (propagated across `sub`/`pkg` visibility boundaries and generic type parameters in `K-IFACE`):
  - Every normal and early-exit (`return`/`?`) path must consume every live linear binding via direct root consumption (`k(...)`, `Ctl::unwind(k)`, plain consuming call `File::close(f)`), return, container/function transfer, destructuring (`let Wrap::(x) = w` / `match`), or an armed consuming `defer` (`E0625` on discard, `_`, `Map::insert` overwrite, `Array::clear`/`Map::clear`, slot overwrite, or unconsumed collection elements; `E0549` on double use, post-consume use, or returning a binding consumed by `defer`). Generic functions that drop, duplicate, conditionally skip, loop over, or suspend an unconstrained `T` across unhandled `ctl` automatically record linearity flags so passing a linear type fails `E0625`/`E0548`, while transparent generic identity (`fn id<T>(x: T) -> T { x }`) remains valid.
  - **Scoped-Access Linear**: User-defined linear types allow pinned `let`/`let mut` bindings, call-scoped `ref`/`mut` parameters (including value-backed `linear type Fd(sub int)`), and 1:1 `recur` state threading without consuming the binding; consuming or returning a linear value through call-scoped `ref`/`mut` access is rejected (`E0528`). `ctl(...)` continuations remain strictly mode-free (`E0401`/`E0402`).
  - Across any unhandled `ctl` call, every live must-consume value must either be passed into that call or be managed by an armed consuming `defer` inside the same `ctl` boundary (`E0625`; a read-only `defer` does not arm).
  - Closures, named local `&up(...)` functions, top-level `let` bindings, and `meta` roots cannot capture or store must-consume linear values (`E0625` / `E0816`).

### Panic Recovery with `Panic::recover`

`Panic::recover` (from `use std/panic`) isolates synchronous panics behind a panic boundary, unwinding active `defer` statements inside `action` before returning `Err(Panic::Error::Panicked(info))`:

```ril
-- File: std/panic.ril
pub type Report(sub str)
pub type Error { Panicked(Report) }

pub fn recover<T>(via action: fn() @& -> infer T) -> infer !<T, Error>
pub fn message(report: Report) -> str { report::_ }
```

```ril
use std/panic

fn parse_header(parts: []str) -> str {
    parts?[1] ?? panic("missing header value")
}

fn isolated_parse(parts: []str) -> new !<str, Panic::Error> {
    Panic::recover \-> parse_header(parts)
}

fn test_recover_panic() -> () {
    assert(isolated_parse(["k", "v"]) == Ok("v"))
    let Err(Panic::Error::Panicked(info)) = isolated_parse(["only_one"]) else { panic("expected panic") }
    assert(len(Panic::message(info)) > 0)
    let mut ext = [1, 2]
    Array::push(mut ext, 3)
    -- let _ = Panic::recover \-> Array::push(mut ext, 4) -- Error [E0608]: outer 'mut' violates panic boundary
}
test_recover_panic()
```

- **Panic boundary (`E0608`)**: `action` must not observe or mutate outer `var`/`mut`/`^mut`/`ref` state, capture outer `ctl(...)` continuations, emit unhandled effects, invoke any outer `ctl` handler or stateful outer `fn` handler, or leak mutable captures. Confined local state, local `with` handlers, and stateless outer `fn` handlers are allowed.
- **Sealed `Panic::Report` (`E0301`, `E0308`, `E0810`)**: Direct construction fails `E0301`, representation access fails `E0308`, and `Panic::message(info)` is runtime-only (`E0810` in static evaluation).
- **Double panic**: Statically eliminated for user `defer` bodies by `E0627: DeferPanicProhibitedError` (panicking operations or callees are prohibited inside `defer`).

---

## Static Computation, Refinements, and Introspection

### Disjoint Call Families and Branch Pruning

```ril
use std/platform

fn line_ending() -> str {
    meta if Platform::OS == "windows" { "\r\n" } else { "\n" } -- Compile-time branch; untaken branch skipped
}
fn describe<T>(x: T) -> str {
    meta match <T> {
        <int> -> "int:{x}"
        _     -> String::repr(x)                            -- Resolved per concrete instantiation of T
    }
}
assert(describe(7) == "int:7" && describe(true) == "true")
```

| Evaluation context | Permitted calls (`E0810` otherwise) |
| :--- | :--- |
| `TypeEval` (Exit B: erased `type` functions, refinements, contracts) | `type` functions, `std/core` erased built-ins (`Len`, `Pre`, `pkg KeyIn` / `In`, `IsTag`, `All`, `Rank`), `meta fn` (with compile-time constant arguments in symbolic mode, `E0814`), confined closures, `Meta::*` introspection, and dual-phase core ops in ground mode (runtime `fn` prohibited, `E0810`) |
| `MetaValue` (Exit A: `meta fn`, `meta let`, `meta(...)`) | `meta fn`, pure static `type` functions (for compile-time constants/predicates; returning `Type<T>` remains forbidden, `E0812`), confined closures, `Meta::*` introspection, and dual-phase core operations (`len`, `clone`, `derive`, `assert`, `panic`, `String::repr`, plus pure `Array`/`Map`/`Set`/`String`/`Bytes`/`Numeric`) |
| `RunTime` (`fn`, closures) | Ordinary `fn`, closures, and runtime/dual-phase built-ins. Enters `MetaValue` (Exit A) explicitly via `meta expr` / `meta(deps...) { ... }` / `meta if` / `meta match` (yielding immutable snapshots); cannot call erased `type` functions directly (`E0810`) and bridges to Exit B solely via return types and `where ->` postconditions |

- **Explicit runtime-only `meta` expressions, stage-capture blocks, `meta if`, and `meta match` (`E0810`, `E0814`, `E0816`)**:
  - `meta expr` / `meta { ... }` / `meta(deps...) { ... }`, `meta if`, and `meta match` are permitted **only** inside runtime functions and closures (`E0810` inside `meta fn`, `meta let`, `meta(...)`, `meta` expressions, or type functions, where code already executes at compile time). Calling a `meta fn` directly in runtime code outside a `meta` context fails `E0810`.
  - `meta(deps...) { ... }` explicitly lists the outer generic type or `meta` parameters captured into a staged compile-time block; referencing any unlisted outer generic/`meta` parameter inside the block fails `E0814`. Tight `meta(...)` without a trailing `{ ... }` block is reserved for declaration metadata attributes; parenthesized `meta` expressions require whitespace (`meta (a + b)`, `E0120` on tight `meta(...)` in expression position).
  - Constant-argument `meta fn` calls fold automatically inside type bounds, refinements, and static proofs.
  - The operand of `meta expr`, the condition of `meta if`, and the scrutinee (plus arm guards) of `meta match` must be compile-time known (`E0814` on outer runtime locals or non-static values, `E0810` on runtime calls).
  - When statically concrete (e.g., over `Platform::OS` or a `meta let` constant), only the selected branch is type-, access-, and codegen-checked; untaken branches are skipped.
  - Plain `if` / `match` in runtime code execute at runtime (`match` on `Type<T>` in runtime code fails `E0816`; write `meta match <T>`).
- **Generic `meta match <T>`**: Checks each arm under its static type fact and resolves to the matching arm per concrete instantiation of `T`.
- **Nonnegative static bounds (`E0815`)**: Negative static sizes or counts where nonnegative static values are required fail `E0815`.

### Pure Type Functions and Result Restrictions

Ril's unified static layer runs pure, deterministic compile-time computation bounded by a compiler step budget (`E0811`) with two exits into runtime code:
- **Exit A (`meta fn` / `meta let`)**: Materializes deeply immutable runtime values via `meta expr` / `meta if` / `meta match` (`E0812` forbids returning `Type<T>`, `E0816` forbids escaping callables, linear resources, or erased symbols).
- **Exit B (Erased `type` functions)**: Returns either `Type<U>` (respecting `K-ERASE-INV`, `E0814`) or an erased scalar (`int`, `bool`, `str`, `bytes`), with zero runtime representation, built on the six irreducible erased `std/core` primitives (`Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`, `Rank`).

```ril
meta fn align_up(n: int, align: int = 4096) -> int {
    assert(n >= 0 && align > 0)
    ((n + align - 1) / align) * align
}
meta let PAGE = align_up(3000)
meta let _ = assert(PAGE == 4096)

type PaddedBuf = \T, xs: []int -> {
    let a = Len<xs> + 1
    <[a]T>
}
```

```ril
-- Rejected compile-time functions, values, and budget overflows:
-- meta let _ = assert(PAGE == 0)         -- Error [E0830]: static assertion failed
-- meta let _ = panic("boom")             -- Error [E0831]: static evaluation panicked
-- meta fn bad_tv() -> Type<int> { <int> } -- Error [E0812]: 'meta fn' cannot return 'Type<T>'
-- meta fn bad_io() @io -> int { 1 }      -- Error [E0813]: 'meta fn' must be pure
-- fn rt_tv(t: Type<int>) -> () {}        -- Error [E0816]: runtime parameter cannot hold 'Type<int>'
-- type Spin = \T -> Spin<T>
-- type Boom = Spin<int>                  -- Error [E0811]: compile-time evaluation budget exceeded
```

- **Pure Static Domain (`E0335`, `E0813`)**: `TypeFunctionExpr`, `meta fn`, and `meta let` permit local `var`/`let mut`, confined closures, `recur` loops, and recursion in ground mode, while forbidding `@Eff` / `&State` annotations (`E0335` on type functions, `E0813` on `meta fn`).
- **Static Value & Storage Boundaries (`E0812`, `E0816`)**: `meta fn` returns and `meta(...)` attributes cannot expose `Type<T>` (`E0812`). `meta fn` returns, `meta let` constants, and `meta(...)` attributes cannot export callables, `ctl(...)` continuations, erased symbols, or must-consume resources, and runtime values, parameters, storage, and closures cannot hold `Type<T>` (`E0816`). `ctl` declarations, `ctl` operations, `ctl` handlers, and `Ctl::unwind` are prohibited in `TypeEval` and `MetaValue` (`E0810`).
- **Compiler Root Evaluation Budget (`E0811`)**: Every compile-time root (`type` application, refinement check, `meta let`, `meta(...)`, static value argument, compile-time `meta fn` call) runs under a deterministic step budget (1 unit per call entry and `recur` jump).
  - Exhausting the budget hard-aborts compilation with uncatchable `E0811` (never folding to `false`/`unsat`; partial type previews in diagnostics are informational only).
- **Static Defects (`E0830`, `E0831`)**: Failed static `assert` hard-aborts compilation with `E0830`; static `panic` or arithmetic defects hard-abort compilation with `E0831`.

```ebnf
MetaLetDecl ::= [ Visibility ] "meta" "let" ( ScreamingSnakeCase | Wildcard ) [ ":" TypeExpression ] "=" Expression
MetaFnDecl  ::= { MetaAttr } [ Visibility ] "meta" "fn" ValueName [ GenericParams ]
                "(" [ ParameterList ] ")" ReturnSpec [ [ SignatureWhereClause ] Block ]
```

### Static Refinements, Termination, and the Layered Proof Solver

`StaticProof` (`|> RefinementPred`) and first-class refinement/range/sized-array/singleton types attach zero-cost compile-time verification obligations backed by erased `type` functions (returning `bool`), integer/`f64` ranges, and parenthesized static boolean expressions `(expr)` (`true` accepts, `false` rejects with `E0323`; non-`bool` fails `E0306`). Verification metadata is completely erased in MIR/codegen and applies in type expressions, record fields (`.{ port |> Between<1, 65535> = 8080, retries |> Nat = 3, slot |> 0..16 = 0 }`), generic parameters, `RegularParam` / `CallableType` parameters, named `FunctionDecl`/`MetaFnDecl` `ReturnSpec`s, immutable `let` bindings (`let x |> NonZero = 5`), `recur` loop state annotations and invariants, and non-linear nominal type invariants (`type Port(1..=65535)` and `sub`-sealed mutable invariants verified via Pack/Unpack).

```ril
pub type Span = .{ lo: int, hi: int }
pub type NonEmptySpan = \s: Span -> s.lo < s.hi
pub type Below = \x: int, hi: int -> 0 <= x && x < hi
pub type MinLen = \xs: []int, n: int -> Len<xs> >= n

pub fn make_span(lo |> Below<hi>, hi |> Positive) -> new |> NonEmptySpan {
    Span.{ lo, hi }
}

pub fn build_range(n |> Nat) -> new [n]int {
    let mut out: []int = []
    recur 0..n as i..end
    where
        (Len<out> == i)
        (i <= end)
        (end == n)
    {
        if i < end {
            out |> mut Array::push(i)
            recur((i + 1)..end)
        }
    }
    out
}

-- Automatic size-change termination (SCT) and explicit `where Rank<...>` clear '@diverge':
pub fn countdown(n |> Nat) -> int {
    if n == 0 { 0 } else { countdown(n - 1) }
}
pub fn ack(m |> Nat, n |> Nat) -> |> Nat
where
    Rank<m, n>
{
    match {
        m == 0 -> n + 1
        n == 0 -> ack(m - 1, 1)
        _ -> ack(m - 1, ack(m, n - 1))
    }
}

fn test_proofs() -> () {
    let lo |> Nat = 2
    let hi |> Positive = 5
    let span = make_span(lo, hi)
    let xs = build_range(3)
    assert(span.hi - span.lo == 3 && xs[2] == 2 && countdown(3) == 0)
}
test_proofs()
```

```ril
-- Rejected static proof and refinement forms:
-- fn bad_colon(n: NonZero) -> int { n }                           -- Error [E0306]: unapplied predicate 'NonZero' is not a Type; write 'n |> NonZero'
-- fn bad_ret() -> NonZero { 1 }                                   -- Error [E0306]: use '-> |> NonZero' or '-> int |> NonZero'
-- fn bad_let() -> int { let n |> Nat = -1; n }                    -- Error [E0323]: fails refinement '0..'
-- fn bad_var() -> int { var n |> NonZero = 5; n = 6; n }          -- Error [E0120]: 'let |> Pred' requires immutable 'let'
-- fn bad_untyped(x) -> int { x }                                  -- Error [E0544]: missing parameter type or leading proof
```

- **Kind discipline & base-type omission (`E0306`, `E0344`, `E0534`)**: First-class range, refinement, sized-array, and literal-union aliases (such as `Nat = 0..`, `Positive = 1..`, `Port`) have kind `Type` and appear directly in nameless type positions (`[Nat]Nat`, `[]Nat`, `?Nat`, `fn(0..n) -> T`) or after `:` / `->`, as well as after `|>` in named positions. Unapplied `bool`-returning `type` functions (such as `NonZero`, `Between`, `InBounds`) have function kind and are rejected in bare `Type` positions (`E0306`); introduce them with `|>`. Whenever a leading `|> Pred` uniquely determines a concrete non-domain subject type, the base type may be omitted across generic value parameters (`<cap |> NonZero = 64>`, `<cap |> Positive>`), record fields (`.{ port |> Between<1, 65535> = 8080, retries |> Nat = 3, slot |> 0..16 = 0 }`), type-function value parameters (`\n |> NonZero -> ...`, `\n |> Nat -> ...`), function/`eff`/callable/closure parameters (`x |> NonZero`, `k |> In<m>`, `fn(int, |> NonZero) -> |> Positive`), immutable `let` bindings (`let x |> NonZero = 5`, `let n |> Nat = 0`), `recur` state annotations (`recur 0 as n |> Nat`), and returns (`-> |> NonZero`, `-> |> Nat`, `-> new |> NonEmptySpan`). When the subject parameter is generic or a closed type set (e.g., `NonEmpty`, `SameLen`, `T: Orderable`), or a return wraps the subject in `?T`/`!<T, E>`, write the explicit base type (`xs: []int |> NonEmpty`, `-> new ?(0..Len<xs>)`); omitting an undetermined base type on a signature/generic parameter fails `E0344` (immutable `let xs |> NonEmpty = [1]` infers its type from the RHS).
- **Erased `std/core` built-in type functions & dual-mode static evaluation (`E0313`, `E0810`, `E0814`, `E0817`)**: `std/core` provides six irreducible erased built-in type functions — `Len<xs>`, `Pre<x>`, `In<key, c>` (`pkg KeyIn`), `IsTag<x, tag>`, `All<xs, P>`, and `Rank<m1, ...>` — plus standard self-hosted erased aliases (`Byte = 0..=255`, `UnicodeScalar = int |> Or<0..=0xD7FF, 0xE000..=0x10FFFF>`, `Implies = \p, q -> !p || q`, `IsSome`, `IsOk`, `NonZero`, `AtLeast`, `AtMost`, `Between`, `NonEmpty`, `LenEq`, `SameLen`, `InBounds`, `WithinLen`, `NonNaN`, `Finite`, `NonZeroF`, `PositiveF`, `NonNegF`, `BetweenF`, `UnitInterval`, `AtLeastLen`, `ImpliesAtLeastLen`, where `NonNaN` is `x == x` and `Finite` is `(x - x) == 0.0`). Calling erased `type` functions in runtime expressions fails `E0810`. With all-constant arguments (ground mode), `type` functions and called `meta fn`s evaluate concretely under `E0811` (and any `E0811`/`E0830`/`E0831` hard-aborts compilation, never folding to `false`/`unsat`). With runtime symbols or `0`-quantity indices (symbolic mode), `type` functions belong to the acyclic total fragment: recursion cycles fail `E0313`, `panic`/`assert` fail `E0810`, `/`/`%`/`<<`/`>>` require `E0361`, called `meta fn`s require compile-time constant arguments (`E0814`), and runtime symbols cannot switch erased base types across `if`/`match` (`E0814`). Type functions may declare block-local `where type Raw(...)` helper nominal types (exported under the qualified identity `Owner::Raw` and exempt from `E0315`), refine them via `|> (\m -> ...)` with product bindings (`let total = r * c`), and construct them via `Owner::(...)` when the expected type supplies the instantiation (`E0340` otherwise). Generic and static `<...>` arguments accept pure static expressions (parenthesize `>`/`>=`/`>>`).
- **4-layer proof solver & post-fixpoint-verified widening (`E0323`, `E0361`, `E0362`)**: Leading generic type parameters of a predicate `type` function deduce automatically from the subject and arguments (`i |> InBounds<xs>`, `k |> In<m>`, `-> new []U |> SameLen<xs>`). Symbolic predicates lower to NNF and are discharged across four deterministic, bounded solver layers:
  - **Layer 0 (`EufTable`)**: Dedicated congruence closure isolated from the integer atom table, versioned McCarthy `Select`/`Store`/`Swap` read-over-write (ROW) reasoning, and greedy distinct-key Map/Set cardinality cliques proving `Len<c> >= k`.
  - **Layer 1 (Sparse Potential DBM, Clauses, `IsTag`, & `Tnum`)**: Sparse potential difference-bound graph over `int` values, nested fields, and `Len<...>` terms, augmented with canonical disequalities (`a - b != k`), bounded disjunctive `||`/`!=` clauses, sum-variant tag tracking (`IsTag` / `!IsTag`), infinite-prefix signed known-bits `Tnum` (`&`, `|`, `^`, `~`, power-of-two detection), exact truncating `/` and `%` toward zero in LIA, and unconditional arithmetic floor `>>` / `<<` (`2^s * q <= a <= 2^s * q + 2^s - 1`).
  - **Layer 2 (CoW Incremental Dual Simplex LIA)**: Copy-on-Write exact-rational Dual Simplex augmented with root Gomory cuts, bounded Branch-and-Bound, bounded Nelson–Oppen equality/bound propagation, and row-interval tightening (arithmetic overflow never returns false `unsat`).
  - **Layer 3 (ND Stride, `ForallFact`, & Strict IEEE-754 `f64`)**: Targeted ND product/stride bounds `f_0 * ... * f_{k-1} <= rhs` (`2 <= k <= 4`), quantified `ForallFact` container invariants (`All<xs, P>`, refined array elements such as `[](0..Len<verts>)`, preserved across indexing, `push`, `xs[i] = v`, and permutations `swap`/`reverse`/`sort`/`sort_by`), and a strict IEEE-754 `f64` classification/interval/transitive-relational domain (`NonNaN`, `Finite`, `NonZeroF`, `PositiveF`, `NonNegF`, `BetweenF`, `UnitInterval`, `IffNaN`, `IffFinite`, outward-rounded integer conversions, `+0.0 == -0.0` equality soundness, and `f64` range types).
  - **Post-fixpoint-verified loop widening**: `recur` loops perform bounded widening `W = S_1 ∇ S_2` guarded by a mandatory inductiveness check (`subsumes(W, S_0) && subsumes(W, F(W))`) with bounded shrinking retries and sound fallback.
- **Termination (`where Rank<...>` & Tarjan SCC LJBA SCT), contracts & `.rili` variance (`E0323`, `E0363`, `E0534`, `E0552`, `E0910`)**:
  - Both `recur` loops and named functions accept `where Rank<e1, e2, ...>` lexicographic non-negative termination measures (`E0323` on failure; `where -> Rank<...>` fails `E0306`). Multi-node Tarjan SCC decomposition with Lee–Jones–Ben-Amram (LJBA) rectangular size-change matrix closure automatically clears implicit `@diverge` for terminating direct/mutual integer, length, range-width, and acyclic deeply-immutable strictly-positive algebraic recursion (never traversing sealed representations or mutable/shared GC-cyclic spines, while preserving call-stack `@abort` on runtime recursive cycles).
  - `CallableType` values, closures, function tables, and `ctl(...)` continuations carry contravariant preconditions and covariant postconditions matched under positional α-equivalence (`E0534` on incompatibility).
  - Accessible nominal invariant types (including `sub`-sealed mutable Pack/Unpack invariants) and Sigma dependent records support `derive(base, \mut d -> ...)` with an inline closure re-verified at closure exit (`E0323`; mid-closure draft coercion fails `E0536`). Persistent dependent types require `Stable` paths (`E0363`), erased `0`-quantity indices cannot evaluate at runtime (`E0817`), public signatures cannot leak private `type` predicates (`E0910`), `.rili` interfaces verify variance compatibility on erased `shape` + contract metadata (`E0552`), failed obligations emit minimal zero-seeking counterexamples and context slices, and `ril inspect --include proofs` reports proved operations and terminating loops/functions.
- **Immutable `let` proofs (`E0120`, `E0323`)**: `let x |> Pred = expr` and `let x: T |> Pred = expr` verify `Pred` on `expr` and seed the proved facts into the block's DBM environment. Trailing `|>` guards on `var`, `let mut`, `let ^mut`, `let ref`, and `let via` bindings are prohibited (`E0120`).
- **Parameter type omission & `meta` callables (`E0544`, `E0344`, `E0810`)**: A `RegularParam`, `MetaParam`, `CallableType` parameter, `StaticValueParamDecl`, `TypeFnParam`, or `ReturnSpec` with a leading `StaticProof` / `PipelineConstraint` may omit its explicit type (`E0544` if neither type nor proof is written; `E0344` if the leading proof does not uniquely determine a concrete type). Callables declaring `MetaParam`s require compile-time static arguments at direct call sites (`E0814`) and cannot decay to runtime `CallableType` values (`E0810`).

### Static Type Values and Type Quotation

`Type<T>` is the exact static type of a compile-time **type value** representing type `T`. `<T>` quotes `T` into a static type value, and `<tv>` inside a type expression unquotes it back into a type:

```ril
type Nullable = \T = int -> <?T>
type Unpack = \T -> {
    let tv: Type<T> = <T>
    <.{ item: <tv> }>
}
type OptInt = Nullable<>
meta let _ = assert(<OptInt> == <?int> && <?int> == <Option<int>> && <!<int, str>> == <Result<int, str>>)
meta let _ = assert(<int> != <f64>)
-- let bad_bare = int                  -- Error [E0319]: bare type in value expression; write '<int>'
```

- **Quotation boundary (`E0319`)**: Bare `Type` in value annotations or bare type names in value expressions (`let x = int`) fail `E0319` (unit constructors such as `None`/`Disconnected` and payload sum constructors such as `Ok` are values).
- **Type-function parameters & defaults (`E0316`, `E0320`, `E0544`)**: Trailing defaults are supported (`E0316` if non-trailing; `E0320` on self/forward references). A `TypeDecl` whose RHS is a `TypeFunctionExpr` forbids `GenericParams` on `TypeDeclHead` (`E0120`), and a `ValueName` `TypeFnParam` omitting `: TypeExpression` requires a `|>` constraint (`E0544` otherwise).

```ebnf
TypeValueType    ::= "Type" "<" TypeExpression ">"
TypeFunctionExpr ::= "\" TypeFnParam { "," TypeFnParam } [ "," ] "->" Expression
TypeFnParam      ::= PascalCase [ TypeConstraint ] [ "=" TypeExpression ]
                   | ValueName [ ":" TypeExpression ] { "|>" PipelineConstraint } [ "=" Expression ]
                   | ModeParamDecl
```

### Structural Type Pattern Matching

```ril
type UserId(int)
type Shape { Circle(f64); Rect(f64, f64); Origin }
type UnwrapAny = \T -> match <T> {
    <!<let OkT, _>>              -> <OkT>
    <?let Inner>                 -> <Inner>
    <_::(let Inner)>             -> <Inner>    -- Matches accessible nominal wrappers
    <_::{ Circle(let R), .. }>   -> <R>        -- Matches accessible sums containing a 'Circle(R)' variant
    <fn(..) @& -> let R>         -> <R>        -- Extracts return type of any fn regardless of params/effects/state
    <.{ id: int, ..let R }>      -> <R>        -- Captures remaining structural record tail
    _                            -> <T>
}
meta let _ = assert(<UnwrapAny<!<int, str>>> == <int> && <UnwrapAny<Result<int, str>>> == <int>)
meta let _ = assert(<UnwrapAny<?str>> == <str> && <UnwrapAny<UserId>> == <int>)
meta let _ = assert(<UnwrapAny<Shape>> == <f64>)
meta let _ = assert(<UnwrapAny<fn(int) @io -> bool>> == <bool>)
meta let _ = assert(<UnwrapAny<.{ id: int, name: str }>> == <.{ name: str }>)
```

- `let U` binds an exact type variable (or `Slot`/`Access` in `let S let A field: ...` / `let A field: ...`; `let _` ignores the mode when paired with a non-`_` type). In array (`<[]_>`), map value (`<[let K: _]>`, `<[_: _]>`), and record field (`<.{ id: _ }>`) type patterns, an unmodified bare `_` wildcards both member storage mode and type. `<(..)>` matches nonempty tuples (`Meta::TypeKind::Tuple`, distinct from `()`). `<fn(..) [CallableAnnot] -> let R>` and `<ctl(..) [CallableAnnot] -> let R>` match callable types structurally using the same effect and state annotations as `CallableType` (`(..)` matches any parameter list; omitting `@`/`&` matches closed pure effects/state; `@` / `@fn` / `&` / `@&` match open effect/state sets; explicit `@Eff` and `&up` / `&up(ref)` / `&^mut` / `&capture` require matching clauses; named `&up(x)` and `&return(...)` fail `E0538`). Bare `PascalCase` heads match concrete nominal or sum constructors (`E0306` on type-constructor pattern variables).
- **Nominal wrapper patterns (`<_::(pat)>`, `<let N::(pat)>`)**: Match any accessible nominal wrapper type (unit nominals have payload `()`), optionally binding the complete outer wrapper type to `N` and matching the payload against `pat` (never `sub`/`pkg`-sealed nominals or sums).
- **Sum type patterns (`<_::{ ... }>`, `<let S::{ ... }>`)**: Match any accessible sum type (never `sub`/`pkg`-sealed sums), optionally binding the complete outer sum type to `S`, with either exact variant matching (`<let S::{ Ok(let V), Err(let E) }>`) or open `..` partial matching (`<_::{ .. }>`, `<let S::{ Circle(let R), .. }>`).

```ebnf
TypePattern           ::= "<" TypePatternInner ">"
TypePatternInner      ::= "_"
                        | "let" PascalCase
                        | "?" TypePatternInner
                        | TypeResultPattern
                        | TypeTuplePattern
                        | TypeRecordPattern
                        | TypeArrayPattern
                        | TypeMapPattern
                        | TypeCallablePattern
                        | TypeFnPattern
                        | TypeNominalPattern
                        | TypeSumPattern
                        | RigidNominalPattern
                        | PrimitivePattern
                        | LiteralPattern
TypeNominalPattern    ::= ( "_" | "let" PascalCase ) "::(" TypePatternInner ")"
TypeSumPattern        ::= ( "_" | "let" PascalCase ) "::{" [ TypeSumVariantList ] "}"
TypeSumVariantList    ::= ".."
                        | TypeSumVariant { "," TypeSumVariant } [ "," ".." ] [ "," ]
TypeSumVariant        ::= PascalCase [ "(" [ TypePatternInner { "," TypePatternInner } [ "," ] ] ")" ]
TypeCallablePattern   ::= ( "fn" | "ctl" ) "(" [ ".." | TypeCallableParam { "," TypeCallableParam } [ "," ] ] ")" [ CallableAnnot ] "->" [ "new" | "ref" | "^mut" ] TypePatternInner
TypeFnPattern         ::= "type" "(" [ ".." | TypePatternInner { "," TypePatternInner } [ "," ] ] ")" "->" TypePatternInner
TypeCallableParam     ::= [ ParameterMode ] TypePatternInner
TypeResultPattern     ::= "!<" TypePatternInner "," TypePatternInner [ "," ] ">"
TypeTuplePattern      ::= "(" ")"
                        | "(" ".." ")"
                        | "(" TypePatternInner "," TypePatternInner { "," TypePatternInner } [ "," ] ")"
TypeRecordPattern     ::= ".{" [ TypeRecordPatternList ] "}"
TypeRecordPatternList ::= TypeRestPattern [ "," ]
                        | TypePatternField { "," TypePatternField } [ "," TypeRestPattern ] [ "," ]
TypePatternField      ::= [ MemberMode ] FieldLabel ":" TypePatternInner
                        | "let" ( PascalCase | "_" ) [ "let" ( PascalCase | "_" ) ] FieldLabel ":" TypePatternInner
TypeRestPattern       ::= ".." [ "let" PascalCase ]
TypePatternAccessMode ::= "mut" | "^mut" | "ref" | "let" ( PascalCase | "_" ) | StorageModeExpression
TypeArrayPattern      ::= "[" [ TypePatternAccessMode ] "]" TypePatternInner
                        | "[" TypePatternAccessMode ";" TypePatternLen "]" TypePatternInner
                        | "[" TypePatternLen "]" TypePatternInner
TypePatternLen        ::= "let" ( ValueName | "_" ) | "_" | ArrayLenSpec
TypeMapPattern        ::= "[" TypePatternInner ":" [ TypePatternAccessMode ] TypePatternInner "]"
RigidNominalPattern   ::= { "Super" "::" } { RigidPatternSegment "::" } RigidPatternSegment
RigidPatternSegment   ::= PascalCase [ "<" TypePatternArg { "," TypePatternArg } [ "," ] ">" ]
TypePatternArg        ::= TypePatternInner | "let" ValueName | ModeLiteral
PrimitivePattern      ::= PrimitiveType
```

### Static Introspection

```ril
meta fn has_key(keys: []str, target: str) -> bool {
    recur 0..len(keys) as i..n {
        if i < n {
            if keys[i] == target {
                true
            } else {
                recur((i + 1)..n)
            }
        } else {
            false
        }
    }
}

meta fn select_fields(fields: []Meta::Field, keys: []str) -> new []Meta::Field {
    let mut out: []Meta::Field = []
    recur 0..len(fields) as i..n {
        if i < n {
            if has_key(keys, fields[i].key) {
                Array::push(mut out, fields[i])
            }
            recur((i + 1)..n)
        }
    }
    out
}

type Select = \T: .{ .. }, keys: []str -> {
    let chosen = select_fields(Meta::fields(<T>), keys)
    <.{ f.slot f.access [chosen as f]: T.(f.key) }>
}

type Model = .{ id: int, var title: str, mut rows: []int }
type Patch = Select<Model, ["title", "rows"]> -- .{ var title: str, mut rows: []int }
type Args(.{ query: str, limit: int = 10 })
meta let _ = assert(Meta::has_default(<Args>, "limit") && !Meta::has_default(<Args>, "query"))
meta let _ = assert(Meta::default_value(<Args>, "limit") == Some(10) && Meta::default_value(<Args>, "query") == None)
meta let _ = assert(Meta::field_keys(<Args>) == ["limit", "query"] && Meta::tuple_len(<(int, str)>) == 2)

fn read_field<T: .{ .. }>(via rec: T, meta key: str |> Meta::KeyOf<T>) -> infer T.(key) {
    rec.(key)
}
fn test_introspection() -> () {
    let m = Model.{ id: 9, title: "init", rows: [1] }
    assert(read_field(m, "title") == "init")
}
test_introspection()
```

```ril
type Doc(str)
meta(Doc::("model"))
type Args(.{
    meta(Doc::("query"))
    query: str,
    limit: int = 10,
})
type Color { Red; Green; Blue }

meta let _ = assert(Meta::type_kind(<Args>) == Meta::TypeKind::Nominal && Meta::type_kind(<int>) == Meta::TypeKind::Primitive)
meta let _ = assert(Meta::sum_tags(<Color>) == ["Blue", "Green", "Red"])
meta let _ = assert(len(Meta::type_attrs(<Args>, <Doc>)) == 1)
meta let _ = assert(len(Meta::field_attrs(<Args>, "query", <Doc>)) == 1)

-- Rejected introspection and mapped-record forms:
-- meta let _ = Meta::fields(<int>)   -- Error [E0358]: 'Meta::fields' requires an accessible record type
-- type BadMap = .{ [[1, 2] as k]: int } -- Error [E0341]: mapped record key must have type 'str'
-- type BadKey = .{ [["fn"] as k]: int } -- Error [E0815]: keyword 'fn' is not a valid FieldLabel
-- type BadIdx = (int, str).(-1)         -- Error [E0815]: negative static tuple index '-1'
```

- **Constituent & raw projection (`T.(k)`, `T::_`)**: Projects field type `T.field` / `T.("field")` on accessible records (Tier 1: only payload and accessed field need visibility), `T.0` / `T.(0)` on tuples, payload type `T.Variant` / `T.("Variant")` on accessible sums (`()` for unit variants), and unwrapped payload type `T::_` on fully accessible nominal wrappers (`()` for unit nominals; `Derived<W>::_` -> `Derived<W::_>`; `E0308` when sealed).
- **`Meta::Slot`, `Meta::Access`, `Meta::Field`, `Meta::TypeKind`, predicates, and structure queries**:
  - `Meta::Slot` (`Let`, `Var`) and `Meta::Access` (`Immut`, `Ref`, `Mut`, `SharedMut`) live in the `Meta` namespace (not re-exported top-level in the prelude). `Meta::Field` is the record alias `.{ key: str, slot: Slot, access: Access, has_default: bool }`.
  - Three irreducible universal scope-invariant compile-time predicates query intrinsic compiler properties: `Meta::type_kind(<T>) -> Meta::TypeKind` (13 variants: `Primitive`, `Unit`, `Never`, `Record`, `Tuple`, `Array`, `Map`, `Sum`, `Nominal`, `Fn`, `Ctl`, `Derived`, `Meta`), `Meta::is_shared_object(<T>) -> bool`, and `Meta::is_linear(<T>) -> bool`.
  - Record, tuple, and sum introspection are strictly separated and target-constrained by pure-Ril checks (`Meta::RecordTarget`, `Meta::NominalRecordTarget`, `Meta::TupleTarget`, `Meta::NonEmptyTupleTarget`, `Meta::SumTarget`, `Meta::DeclaredTarget`, `Meta::SumTagOf`):
    - `Meta::field_keys<T |> Meta::RecordTarget>(<T>) -> []str` (pure-Ril self-hosted over `Meta::fields`) returns field keys in UTF-8 byte order; `Meta::fields<T |> Meta::RecordTarget>(<T>) -> []Meta::Field` returns full field descriptors (requires Tier 2 full accessibility, `E0308` if any field is sealed).
    - `Meta::tuple_len<T |> Meta::TupleTarget>(<T>) -> int` returns tuple arity (`0` for `()`).
    - `Meta::sum_tags<T |> Meta::SumTarget>(<T>) -> []str` (pure-Ril self-hosted over `Meta::sum_cases`) lists deduplicated case tags in UTF-8 byte order; `Meta::sum_cases<T |> Meta::SumTarget>(<T>) -> []Meta::SumCase` returns `.{ tag: str, arity: int }` descriptors (`E0301` non-sum; `E0308` sealed sum).
- **Mapped records & tuples (types and values)**:
  - Record types (`.{ [ModeModifier] [expr as pat]: Type }`) and value-level mapped record literals (`.{ [expr as pat]: expr }` / `Alias.{ [expr as pat]: expr }`) iterate static `[]str` or `[]Meta::Field` collections. Keys must be valid non-keyword `FieldLabel`s (`E0815`) without duplicates (`E0210`; `E0341` on invalid element/key types).
  - Mapped tuple types (`([expr as pat]: Type)`) and values (`([expr as pat]: expr)`) iterate static collections to synthesize nonempty tuples (`E0312` on single-element tuples; empty comprehension yields `()`).
- **Generic inverse nominal wrapping, dynamic member reflection & exhaustive sum dispatch (`T::(raw)`, `::[expr]`, `Meta::dispatch`)**:
  - Inside a `meta match <T>` arm matching `<_::(let Inner)>`, `T::(raw)` constructs the generic nominal wrapper from an `Inner` value (enforcing `E0308` on sealed types and `E0323` on unverified nominal invariants per concrete instantiation).
  - `S::[tag](args)` constructs a sum case dynamically from a compile-time `str` tag (`E0301` non-sum, `E0336` unknown case).
  - `Meta::dispatch(value, \meta c, payload -> ...)` (or `value |> Meta::dispatch \meta c, payload -> ...`) is a dual-phase exhaustive sum dispatcher requiring an inline closure handler (`E0301` non-sum or non-inline handler, `E0308` sealed sum, `E0406` access-mode modifier): each case of `T` is specialized statically with `c: Meta::SumCase` and `payload: T.(c.tag)` (`()` for unit cases, single type `A` for 1-ary, tuple `(A, B, ...)` for multi-ary), supports mutually-exclusive outer `mut` captures, `return` from the dispatch result, and linear sum consumption (`E0625`).
  - `Namespace::[name]` / `Namespace::[name](args)` resolves a member statically on a `sub` or module namespace by compile-time `str` name (`E0201` private, `E0202` missing).
- **Metadata, defaults & declaration reflection (`Meta`)**: `Meta::type_attrs<T |> DeclaredTarget, A>(<T>, <A>)`, `Meta::field_attrs<T |> NominalRecordTarget, A>(<T>, key, <A>)`, `Meta::sum_attrs<T |> SumTarget, A>(<T>, tag |> SumTagOf<T>, <A>)`, `Meta::fn_attrs(fn_ref, <A>)`, `Meta::eff_ops(Eff)`, `Meta::eff_op_attrs(Eff, op_name, <A>)`, `Meta::sub_fn_names(Sub)`, `Meta::sub_fn_attrs(Sub, fn_name, <A>)`, self-hosted `Meta::has_default<T |> NominalRecordTarget>(<T>, key)`, and `Meta::default_value<T |> NominalRecordTarget>(<T>, key) -> ?T.(key)`.

```ebnf
MappedRecordType          ::= ".{" [ ModeModifier ] MappedComprehensionClause ":" TypeExpression "}"
MappedRecordExpr          ::= [ QualifiedName ] ".{" [ ModeModifier ] MappedComprehensionClause ":" Expression "}"
MappedTupleType           ::= "(" MappedComprehensionClause ":" TypeExpression ")"
MappedTupleExpr           ::= "(" MappedComprehensionClause ":" Expression ")"
MappedComprehensionClause ::= "[" Expression "as" Pattern "]"
ModeModifier              ::= RecordFieldMode | MappedModeExpr [ MappedModeExpr ] | "var" MappedModeExpr | MappedModeExpr ( "mut" | "^mut" | "ref" )
MappedModeExpr            ::= QualifiedName { "." FieldLabel | "::_" }
DynamicMemberExpr         ::= QualifiedName "::" "[" Expression "]" [ "(" [ ArgumentList ] ")" ]
```

### Declaration Metadata Attributes

Compile-time `meta(expr1, expr2)` attributes attach deeply immutable constant values (`E0814` on non-static expressions; `E0812`/`E0816` on type values or callables).
- Permitted on nominal wrapper/marker types, sums, `sub` declarations, nominal root record fields, sum cases, effects, effect operations, and functions (`E0708` on transparent aliases, structural record fields, `use` imports, `defer` statements, or local `let`/`var`).
- **Typed attribute constraints (`Meta::AttrSpec`)**: Annotating an attribute type declaration with `meta(Meta::AttrSpec::(.{ targets: [Meta::AttrTarget::...], unique: true }))` (`Meta::AttrTarget` variants: `TypeDecl`, `Field`, `SumCase`, `Fn`, `Effect`, `EffectOp`, `Sub`) validates allowed attachment targets and uniqueness at every declaration site (`E0708`).

```ril
pub type Route(str)
pub type Role(str)

meta(Route::("/users"), Role::("admin"))
pub type CreateUserReq(.{
    meta(Role::("pii"))
    email: str,
})
-- meta(Route::("/x")) type BadAlias = int              -- Error [E0708]: 'meta(...)' prohibited on transparent alias
-- type BadFieldMeta = .{ meta(Role::("pii")) id: int } -- Error [E0708]: structural record field forbids 'meta(...)'
```

```ebnf
MetaAttr    ::= "meta" "(" MetaArgList ")"
MetaArgList ::= Expression { "," Expression } [ "," ]
```

---

## Modules, Packages, Visibility, and Prelude

### Modules and Compilation Units

Ril enforces a **one-file-one-module** model with pure constant top-level initialization and non-generic isolated inline `sub` namespaces:

```ril
-- File: math/circle.ril
pub meta let PI = 3.141592653589793
pkg let internal_eps = 1.0e-9
type Hidden = .{ r: f64 }

pub fn area(r: f64) -> f64 { PI * r * r }             -- Zero '&up' needed for pure module constant 'PI'
pkg fn label_linear(linear: str) -> str { linear }    -- 'pkg' is package visibility; 'linear' is contextual

pub sub UnitCircle {
    pub type Rad(sub f64)
    pub fn zero() -> Rad { Rad::(0.0) }               -- 'Rad::(...)' allowed inside defining 'UnitCircle'
    pub fn circumference() -> f64 { 2.0 * Super::PI } -- Isolated 'sub' reaches parent 'PI' via 'Super::'
}
```

```ril
-- Rejected module, sub-scope, and top-level purity forms:
-- sub UnitCircle { let _ = PI }                   -- Error [E0204]: 'PI' not in scope without 'Super::'
-- let _r = UnitCircle::Rad::(1.0)                 -- Error [E0308]: 'Rad' representation is sealed outside 'UnitCircle'
-- meta let _K = Meta::fields(<UnitCircle::Rad>)   -- Error [E0308]: 'Rad' representation is sealed outside 'UnitCircle'
-- use Super::PI                                   -- Error [E0208]: file root has no enclosing 'Super'
-- pub fn leak() -> new Hidden { Hidden.{ r: 1.0 } } -- Error [E0910]: 'pub' signature leaks private 'Hidden'
-- var global_hits = 0                             -- Error [E0906]: top-level mutable state is prohibited
-- let boot_ts = Clock::now()                      -- Error [E0202]: top-level initializer must be pure
```

| Compilation unit / scope | Role & rules |
| :--- | :--- |
| **Executable Root (`.ril`)** | Non-`sub` entry file, unimportable (`E0208`); forbids root `pub`/`pkg` (`E0905`) and requires private root `fn main` (`E0903`, `E0904`) |
| **Library Module (`.ril`)** | Importable module named `to_pascal_case(file_stem)`; forbids `fn main` (`E0904`). Items default to file-private (`E0201`); files with zero root `pub` items have `pkg` visibility (`E0201` outside package) |

- **Inline `sub` (`[Visibility] sub Name`)**: Non-generic `PascalCase` namespace at file or `sub` top-level (`E0703` in statements, `E0702`/`E0704` in `where`, `E0203` on `sub Super`, `E0904` on `fn main`).
  - **Scope isolation**: Only the prelude is automatically in scope; `Super::` accesses enclosing file/`sub` items (`E0208` at file root); downward access requires `pub` or same-package `pkg` (`E0201`).
  - **Representation visibility boundary**: `sub`-sealed payloads, fields, and sums stay transparent strictly within their exact defining file or `sub` (`E0308` outside); `pkg`-sealed representations stay transparent across the defining package and sealed outside (`E0308`).
- **Top-Level Purity (`E0202`, `E0906`, `E0205`)**: File and `sub` top-level allow only pure deeply immutable `ValueName` `let` constants and `ScreamingSnakeCase` `meta let` constants (needing zero `&up` when read; `ScreamingSnakeCase` is exclusive to `meta let`, `E0101`).
  - Mutable, shared, or live `ref` top-level bindings (`var`, `let mut`, `let ^mut`, `let ref`) fail `E0906`; impure initializers fail `E0202`; top-level `?` fails `E0205`.

```ebnf
SourceFile ::= ModuleFile
ModuleFile ::= { ModuleItem Separator } [ ModuleItem ] EOF
ModuleItem ::= UseDecl | SubDecl | FunctionDecl | MetaFnDecl | MetaLetDecl
             | LetDecl | TypeDecl | NominalTypeDecl
             | SumTypeDecl | EffectDecl
SubDecl    ::= { MetaAttr } [ Visibility ] "sub" PascalCase "{" { SubItem Separator } [ SubItem ] "}"
SubItem    ::= ModuleItem
Visibility ::= "pub" | "pkg"
```

### Module Imports and Visibility

```ril
-- Context: math/circle.ril
use pkg/math/circle
use pkg/math/circle::(PI, area, UnitCircle as Uc)
```

```ril
-- Rejected imports and visibility leaks:
-- sub Helper { type Local = .{ x: int }; pub fn expose() -> new Local { Local.{ x: 1 } } } -- Error [E0910]: leaks private 'Local'
-- use pkg/math/missing                -- Error [E0208]: module 'pkg/math/missing' not found
-- use pkg/math/circle::nonexistent    -- Error [E0209]: 'nonexistent' not found in 'Circle'
-- let _ = Circle::Hidden.{ r: 1.0 }   -- Error [E0201]: 'Hidden' is private to 'Circle'
-- use pkg/net/a_b                     -- Error [E0102]: derived 'AB' violates PascalCase acronym rule
```

- **Package Roots & Dependency Acyclicity (`E0208`, `E0209`)**: `pkg/...` resolves inside the current package, `std/...` resolves standard-library modules, and `<dep>/...` resolves mounted dependencies (mount names `pkg` and `std` are prohibited; missing modules or single-segment paths fail `E0208`; absent members fail `E0209`). Modules and inline `sub`s cannot import themselves (including `sub` importing its enclosing file by path or referencing its own module binding indirectly via the Prelude, `E0208` / `E0204`). Both cross-package dependency cycles and intra-package module (file) dependency cycles are prohibited (`E0208`), while mutually recursive declarations within the same module file remain allowed. Standard-library modules form a strict acyclic DAG (`std/core` -> core collection/meta modules -> remaining `std/*` -> `std/prelude`) with no implicit Prelude injection.
- **Default Module Binding (`E0102`, `E0203`)**: Unaliased `use pkg/http_server` binds `HttpServer` (`to_pascal_case("http_server")`), rejecting invalid acronym casings (`a_b` -> `AB`) and digit-leading segments (`sha_256`; write `sha256.ril` -> `Sha256`) with `E0102`, and rejecting `super.ril` with `E0203`.
- **Visibility Hierarchy & Local Imports (`E0201`)**: `private(scope) < pkg < pub`. Reachability along an inline `sub` path is capped by every enclosing `sub`, and `pub use` cannot widen target visibility (including `pub use PrivateSum::Variant`, `E0201`). Private `use` declarations may also appear inside function/expression blocks to import sum variants or items into the local block scope (e.g., `use Shape::(Circle, Rect)` or `use Shape::Circle as C`).
- **Interface Consistency (`E0910`)**: Every type, transparent field/variant, `TypeFunctionExpr` body, parameter/field default, and unhandled `@Eff` in a declaration must be accessible from every scope that can reach that declaration (`sub`-sealed internal representations remain private; `pkg`-sealed internal representations must be at least `pkg`-accessible).
- **Declarative Resource Embedding (`[pub | pkg] use "path.ext" as NAME: str | bytes`)**: Embeds a static asset file at module or `sub` scope as a compile-time and runtime constant (`E0120` inside blocks; `NAME` uses `ScreamingSnakeCase`).
  - Default expression type is `str` or `bytes` (not a singleton literal type), with exact `Len<NAME>` automatically seeded into the static proof solver; `: str` validates UTF-8 (`E0815`) and normalizes `\r\n` to `\n`, while `: bytes` preserves raw bytes verbatim.
  - **Security & quotas (`E0208`)**: Paths must be relative, slash-separated, symlink-safe, case-matched, and inside the package's `[resources] roots` allowlist (default `["assets"]`; `ril.toml`, `.git`, `.env*`, `*.ril`, `*.rili`, `*.pem`, `*.key`, `id_rsa`, `id_ed25519` are unconditionally denied). Per-file limit is 4 MiB and per-package total is 32 MiB.
  - **Privacy & `.rili` isolation (`E0201`)**: Non-`pub` embedded resources cannot be referenced inside the transitive evaluation closure of any `pub` `meta fn`, `pub meta let`, or transparent `pub type` (`E0201`). `.rili` interfaces emit only `pub` resources into a content-addressed `blobs` table and rewrite their declarations to pathless `"blob:<sha256>"` URIs. Runtime payloads deduplicate by SHA-256 into read-only static `rodata` with zero-copy access.

```ebnf
UseDecl     ::= [ Visibility ] "use" FilePath [ "as" PascalCase ]
              | [ Visibility ] "use" ModulePath "::" ( "(" ImportList ")" | "*" | ImportItem )
              | [ Visibility ] "use" StringLiteral "as" ScreamingSnakeCase ":" ( "str" | "bytes" )
PackageRoot ::= "pkg" | "std" | SnakeCase
FilePath    ::= PackageRoot "/" SnakeCase { "/" SnakeCase }
ModulePath  ::= FilePath { "::" PascalCase }
              | "Super" { "::" "Super" } { "::" PascalCase }
              | PascalCase { "::" PascalCase }
ImportList  ::= ImportItem { "," ImportItem } [ "," ]
ImportItem  ::= Identifier [ "as" Identifier ]
```

### Program Entry Point

```ril
use std/fs

fn main() @io -> new !<(), str> {
    with Fs::with_read_host
    let raw = Fs::read_text("config.json")?
    if raw == "" { Err("empty config") } else { Ok() }
}
-- Missing 'fn main' in executable root       -- Error [E0903]
-- fn main(argc: int) -> int { argc }         -- Error [E0904]: invalid 'main' signature
-- sub Sub { fn main() -> () {} }             -- Error [E0904]: 'main' prohibited inside 'sub'
-- pub let root_export = 1                    -- Error [E0905]: 'pub' prohibited in executable root
```

- **Signature (`E0903`, `E0904`, `E0612`)**: `main` must be a non-public, non-generic ordinary `fn` at the executable root taking `()` and returning `()`, `!<(), str>`, or `new !<(), str>` (`E0903` if missing, `E0904` if malformed or inside `sub`). It may declare `@io` (`E0612` on unhandled user-defined `eff`).
- **Exit status**: Returning `()` / `Ok()` exits `0`; returning `Err(msg)` prints `msg` + `\n` to stderr and exits `1`.

### Prelude Scope

The implicit prelude encloses every compilation unit and inline `sub`:
- **Types & effects**: Primitive types, range/refinement aliases `Nat` (`0..`), `Positive` (`1..`), `Byte` (`0..=255`), and `UnicodeScalar` (`int |> Or<0..=0xD7FF, 0xE000..=0x10FFFF>`), the closed type set `Orderable` (`int | f64 | str | bytes`), `Option<T>` (`?T`; exports `Some`, `None`), `Result<T, E>` (`!<T, E>`; exports `Ok`, `Err`), `Ordering` (`Ordering::Less`, `Ordering::Equal`, `Ordering::Greater`), `Set<T>`, `Derived<T>`, and `@io`.
- **Static checks & erased `std/core` type functions**: `LenTarget`, `KeyType`, `InElem`, the six irreducible erased built-in type functions (`Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`, `Rank`), the self-hosted statically polymorphic `In` (`type(T) -> bool`, ranges, maps, `Set<T>`, `Derived<T>`) and higher-order predicate combinators (`Not`, `And`, `Or`, `Implies`, `IsSome`, `IsOk`, `IffIn`, `IffFinite`, `IffNaN`), standard self-hosted erased predicate aliases (`NonZero`, `AtLeast`, `AtMost`, `Between`, `NonEmpty`, `LenEq`, `SameLen`, `InBounds`, `WithinLen`, `NonNaN`, `Finite`, `NonZeroF`, `PositiveF`, `NonNegF`, `BetweenF`, `UnitInterval`, `AtLeastLen`, `ImpliesAtLeastLen`), and `Meta::*` checks (`Meta::SharedObject`, `Meta::KeyOf`, `Meta::SumTagOf`).
- **Core modules**: `Ctl` (`Ctl::unwind`, exported via `pub sub Ctl` in `std/core`), `Range` (`Range::each`, `Range::each_inclusive`, `Range::fold`), `Array` (including boundary accessors `Array::first`, `Array::last`, proved mutators/extractors `Array::push`, `Array::clear`, `Array::swap`, `Array::with_pair_mut`, `Array::insert`, `Array::remove`, `Array::reverse`, `Array::sort`, `Array::sort_by`, `Array::contains`, `Array::index_of`, `Array::binary_search_by`, `Array::repeat`, `Array::concat`, `Array::concat_all`, `Array::extend`, `Array::each`, `Array::try_each`, `Array::each_indexed`, `Array::build`, `Array::map`, `Array::flat_map`, `Array::filter_map`, `Array::zip`, and destructive extractors `Array::pop`, `Array::pop_front` returning `new ?T`), `Map` (including destructive extractors `Map::replace`, `Map::remove` returning `new ?V`, `Map::pop_entry` returning `new ?(K, V)`, linear-safe `Map::keys`, plus `Map::values`, `Map::entries`, `Map::each`, `Map::from_entries`, `Map::map_values`, `Map::filter`, `Map::merge`; $O(1)$ membership uses `in(k, m)`), `Set` (including set algebra `Set::union`, `Set::intersection`, `Set::difference`, `Set::symmetric_difference`, `Set::is_subset`, `Set::is_disjoint`; $O(1)$ membership uses `in(x, s)`), `String`, `Bytes`, `Numeric`, `Math`, `Options`, `Results`, and `Meta` (providing `compile_error`, `Access`, `Slot`, `Field`, `SumCase`, `AttrTarget`, `AttrSpec`, `TypeKind`, `DeclaredTarget`, `RecordTarget`, `NominalRecordTarget`, `TupleTarget`, `NonEmptyTupleTarget`, `SumTarget`, `FieldKey`, `SumTagOf`, `KeyOf`, `SharedObject`, `KeyType`, `type_kind`, `is_shared_object`, `is_linear`, `type_name`, `field_keys`, `fields`, `tuple_len`, `sum_tags`, `sum_cases`, `dispatch`, `type_attrs`, `field_attrs`, `sum_attrs`, `fn_attrs`, `eff_ops`, `eff_op_attrs`, `sub_fn_names`, `sub_fn_attrs`, `has_default`, `default_value`).
- **Explicit standard imports (16 opt-in modules)**: host/capability modules `use std/panic`, `use std/platform`, `use std/io` (`@Io::Ops`, `Io::with_host`, `Io::with_capture`), `use std/path`, `use std/fs` (`@Fs::Read`, `@Fs::Write`, `@Fs::Ops`, `Fs::with_host`, `Fs::with_read_host`, `Fs::with_memory`), `use std/env` (`@Env::Ops`, `Env::with_host`, `Env::with_fake`), `use std/time` (`@Time::Clock`, `@Time::Sleep`, `@Time::Ops`, `Time::with_host`, `Time::with_fake`, `Time::with_fake_clock`, `Time::with_fake_sleep`), `use std/process` (`@Process::Ops`, `Process::with_host`, `Process::with_fake`, `Process::exit`), and `use std/os` (`@Os::Ops`, `Os::with_host`); plus pure higher-level libraries and testing `use std/fmt`, `use std/cli`, `use std/diff`, `use std/json`, `use std/toml`, `use std/regex`, and `use std/testing`.

#### Built-in Foundational Operations

| Built-in | Canonical signature | Phase & specification |
| :--- | :--- | :--- |
| `len` | `pub fn len<T \|> LenTarget>(via item: T) -> int` | Dual-phase: scalar count of `str`, byte count of `bytes`, element/entry count of `[]T`, `[K: V]`, `Set<T>` (and `Derived` wrappers thereof; admits `ref` on collections at runtime; `E0401` on `ref str`; erased static-layer equivalent is `Len<xs>`) |
| `clone` | `pub fn clone<T \|> Meta::SharedObject>(via value: T) -> new T` | Dual-phase: deep copy of a clonable `SharedObject` graph into isolated `new T` (`E0301` on value-type or callable roots and graphs containing `ctl(...)` or `Derived` handles, `E0530` on live callable environments) |
| `derive` | `pub fn derive<T \|> Meta::SharedObject>(base: T, via update: fn(mut Derived<T>) @fn & -> ()) -> T` | Dual-phase: path-targeted functional update on immutable `SharedObject` (`E0536`, `E0607`, `E0616`) |
| `Len` / `Pre` / `KeyIn` / `IsTag` / `All` / `Rank` / `In` (`std/core`) & `in(...)` | `pub type Len<xs: T, T \|> LenTarget> -> int`<br>`pub type Pre<x: T, T> -> T`<br>`pkg type KeyIn<key: C \|> KeyType, c: C, C> -> bool`<br>`pub type IsTag<x: T, tag: str, T> -> bool`<br>`pub type All<xs: []T, p: type(T) -> bool, T> -> bool`<br>`pub type Rank<measure: int> -> bool`<br>`pub type In = \x: Target \|> InElem, target: Target, Target -> ...` | Static layer (Exit B, erased; `E0810` in runtime expressions): `Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`, and `Rank` are the six irreducible erased primitives; `In` is self-hosted via static polymorphism and higher-order static type functions (`type(...) -> ...`, strictly static-only, `E0810` in runtime/`meta` positions; arbitrary-order non-recursive expansion and inline static predicate closures `(\x: T -> ...)`). In the static type layer, ranges (`lo..hi`, `lo..=hi`, `lo..`, `..hi`, `..=hi`) lower as anonymous unary `type(int \| f64) -> bool` predicates (including `Finite` on `f64`), so `In<x, target>` accepts any range, named unary predicate (`Nat`, `Positive`, `Even`), or `Map`/`Set`/`Derived` container (and composes with `Not`, `And`, `Or`, `IffIn`). The keyword special form `in(x, target)` (and pipeline sugar `x \|> in(target)`) is the sole $O(1)$ runtime/`meta` membership check for `int`/`f64` ranges (NaN-safe, single evaluation of `x`), `Map`/`Set`/`Derived` (automatically establishing `In<k, c>` in DBM), and `meta` closed type-sets (`in(<T>, <Orderable>)`, with `meta if` domain narrowing); runtime `in(x, PredicateTypeFn)` is rejected (`E0810`), and `Array`/`str`/`bytes` (which use $O(N)$ `::contains`), bare `..`, user overloading, and first-class `in` values are forbidden |
| `Ctl::unwind` (`std/core`) | `pub fn unwind<T>(k: T) -> ()` | Runtime (exported via `pub sub Ctl` in `std/core` and prelude `Ctl`): synchronously unwinds `ctl(...)` continuation `k`'s armed `defer` stack frames LIFO and returns `()` (`E0810` in static eval; `E0301` on non-`ctl(...)`; `no_ctl`, legal inside `defer`; charges residual `&S`, `@io`, and `fn`-op `@Eff` labels) |
| `Panic::recover` (`std/panic`) | `pub fn recover<T>(via action: fn() @& -> infer T) -> infer !<T, Panic::Error>` | Runtime: panic-isolated containment (`E0608`) |
| `Panic::message` (`std/panic`) | `pub fn message(report: Panic::Report) -> str` | Runtime: extracts human-readable message from `Panic::Report` (`E0810` in static eval) |
| `Meta::type_name` | `pub meta fn type_name<T>(target: Type<T>) -> str` | Static only: diagnostic display string of `T` |
| `Meta::type_kind` | `pub meta fn type_kind<T>(target: Type<T>) -> Meta::TypeKind` | Static only: universal scope-invariant 13-variant `Meta::TypeKind` classification of `T` |
| `Meta::is_shared_object` / `is_linear` | `pub meta fn is_*<T>(target: Type<T>) -> bool` | Static only: universal scope-invariant `bool` predicates |
| `Meta::field_keys` / `fields` | `pub meta fn field_keys<T \|> Meta::RecordTarget>(target: Type<T>) -> []str`<br>`pub meta fn fields<T \|> Meta::RecordTarget>(target: Type<T>) -> []Meta::Field` | Static only (`field_keys` self-hosted over `fields`): field key array (`[]str`) or `Field` descriptors (`key`, `slot`, `access`, `has_default`) of fully accessible record `T` (`E0358` non-record, `E0308` sealed representation/field) |
| `Meta::tuple_len` | `pub meta fn tuple_len<T \|> Meta::TupleTarget>(target: Type<T>) -> int` | Static only: tuple element count (`0` for `()`; `E0358` non-tuple, `E0308` sealed representation) |
| `Meta::sum_tags` / `sum_cases` | `pub meta fn sum_tags<T \|> Meta::SumTarget>(target: Type<T>) -> []str`<br>`pub meta fn sum_cases<T \|> Meta::SumTarget>(target: Type<T>) -> []Meta::SumCase` | Static only (`sum_tags` self-hosted over `sum_cases`): case tags (`[]str`) or `SumCase` descriptors (`tag`, `arity`) of accessible sum `T` (`E0301` non-sum, `E0308` sealed sum) |
| `Meta::dispatch` | `pub fn dispatch<T \|> Meta::SumTarget, H, R>(value: T, handler: H) -> R` | Dual-phase: exhaustive static sum dispatch with inline `\meta c, payload -> ...` handler (`c: Meta::SumCase`, `payload: T.(c.tag)`; `E0301` non-sum/non-inline, `E0308` sealed sum, `E0406` mode modifier) |
| `Meta::type_attrs` / `field_attrs` / `sum_attrs` | `pub meta fn type_attrs<T \|> Meta::DeclaredTarget, A>(target: Type<T>, attr: Type<A>) -> []A`<br>`pub meta fn field_attrs<T \|> Meta::NominalRecordTarget, A>(target: Type<T>, meta key: str \|> Meta::KeyOf<T>, attr: Type<A>) -> []A`<br>`pub meta fn sum_attrs<T \|> Meta::SumTarget, A>(target: Type<T>, meta tag \|> Meta::SumTagOf<T>, attr: Type<A>) -> []A` | Static only: type-, nominal-field-, and sum-case-level attribute reflection in source order |
| `Meta::fn_attrs` / `eff_ops` / `eff_op_attrs` / `sub_fn_names` / `sub_fn_attrs` | `pub meta fn fn_attrs<F, A>(target: F, attr: Type<A>) -> []A`<br>`pub meta fn eff_ops<E>(target: E) -> []str`<br>`pub meta fn eff_op_attrs<E, A>(target: E, op: str, attr: Type<A>) -> []A`<br>`pub meta fn sub_fn_names<S>(target: S) -> []str`<br>`pub meta fn sub_fn_attrs<S, A>(target: S, name: str, attr: Type<A>) -> []A` | Static only: declaration-level attribute and member reflection over functions, effects, and `sub`/module namespaces |
| `Meta::default_value` | `pub meta fn default_value<T \|> Meta::NominalRecordTarget>(target: Type<T>, meta key: str \|> Meta::KeyOf<T>) -> ?T.(key)` | Static only: evaluates static default value of root field `key` (`Some(val)` / `None`; `E0814` non-static default, `E0816` non-meta value) |
| `compile_error` | `pub meta fn Meta::compile_error(message: str) -> never` | Static only: emits compile-time diagnostic `E0832` with `message`, anchored at the enclosing type/meta instantiation site |
| `panic` | `pub fn panic(message: str) -> never` | Dual-phase: LIFO panic unwinding at runtime; `E0831` in static eval |
| `assert` | `pub fn assert(condition: bool, message: str = "assertion failed") -> () where -> (condition)` | Dual-phase: panics with `message` when `false` at runtime; `E0830` when `false` in static eval; injects `condition` as a postcondition fact after normal return |
| `Io::print` / `Io::println` (`std/io`) | `pub fn print(text: str) @Io::Ops -> ()`<br>`pub fn println(text: str) @Io::Ops -> ()` | Runtime (`@Io::Ops`, bridged to `@io` via `Io::with_host` / `Os::with_host` or captured purely via `Io::with_capture`): best-effort non-panicking UTF-8 writes to stdout (safe inside `defer`); requires explicit `use std/io` |

---

## Formal Static Semantics and Type Kernel

### Static Contexts and Judgment Forms

```text
C = (D; Delta; Gamma; Phi; F; q)
J = (access, provenance, obligations, latent effects and state, confinement, normal-completion flow)

C |- A : Type                         well-formed data type
C |- a : Static(K)                    static argument of kind K
C |- A equiv B                        type equivalence
C |- A <: B                           subtyping
C |- Receive(actual, target)          mode and provenance reception
C |- MatchCallable(actual, expected)  callable compatibility
C |- e => T ; J                       bidirectional synthesis
C |- e <= T ; J                       bidirectional checking
C |- e <= TypeResult ; J              type-producing result checking
```

| Context component | Contents |
| :--- | :--- |
| `D` | Package (`pkg`) and module scopes, visibility/opacity, effect operation kinds (`fn` vs. `ctl`), built-in primitive signatures |
| `Delta` | Abstract type, static value, member-mode, and record-tail parameters |
| `Gamma` | Value bindings, slot/access modes, callable/continuation signatures, confinement scope tags |
| `Phi` | Declared generic constraints and static `match <T>` branch type facts |
| `F` | Source sets, active `new` paths, aliasing/exclusivity, active `defer` / `with` LIFO stack, `Result` (`E0720`) and must-consume (`E0625`) obligations |
| `q` | Layer / exit: `TypeEval` (static Exit B: erased `type` functions, types, refinements, contracts), `MetaValue` (static Exit A: `meta fn`/`meta let` materialization), or `RunTime` (`fn`, closures) |

### Type Formation and Binding

- **K-TYPE**: Primitives, abstract parameters in `Delta`, well-kinded generic applications, distinct-label records, arity-$0$ or $\ge 2$ immutable-slot tuples, valid-mode collections, complete `CallableType` signatures, `Type<A>`, and forward-evaluated computed types form valid types.
- **K-TYPE-TAIL**: `.{ fields L, ..R }` is well-formed iff `R` instantiates to a structural record tail whose labels are disjoint from `L` (`E0306` on non-record `R`, `E0212` on overlapping labels).

### Type Equivalence and Recursive Types

```ril
type Pair = .{ a: int, b: str }
meta let _ = assert(<Pair> == <.{ b: str, a: int }> && <?int> == <Option<int>>)

sub TokenMod {
    pub type Tok(sub str)
    pub fn make(s: str) -> Tok { Tok::(s) }   -- OK: Tok::(...) inside defining 'sub'
    meta let _ = assert(<Tok> != <str>)       -- Distinct identity in Type<Tok>
}
let _t: TokenMod::Tok = TokenMod::make("abc")
-- let _bad = TokenMod::Tok::("abc")          -- Error [E0308]: sealed outside 'TokenMod'
```

- **Alias expansion (`K-EQ`)**: `?T` ≡ `Option<T>`, `!<T, E>` ≡ `Result<T, E>`, and type aliases `type A = B` expand directly; cyclic aliases without nominal or sum indirection fail `E0313`.
- **Structural & nominal identity (`K-EQ`)**: Structural records compare equal up to field reordering when labels, types, and `Slot`/`Access` modes match. Nominal and sum types compare by declaration identity and static argument equivalence (IEEE bits for `f64` with `-0.0 != 0.0` and NaNs agreeing; structural equivalence for collections/records; type equivalence for `Type<A>`).
- **Representation visibility scope**: Inside its exact defining file or `sub`, `type A(sub Rep)` permits `A::(...)` and `x::_` while keeping `<A> != <Rep>`; outside (including parent/child `sub`s), representation access fails `E0308` (`pkg` widens transparency to the defining package).

### Subtyping, Reception, and Callable Compatibility

**`K-RECV` (`Receive`)** validates receiving a value's mode and sources into a target binding, parameter, element, or return schema:

| Target mode | Accepted input | Key diagnostics |
| :--- | :--- | :--- |
| Plain immutable | Plain deeply immutable value, or `new` result with freezable `new` subgraphs and deeply immutable existing-source boundaries | `E0535` (surviving writers or `ref` mode/sources) |
| Persistent `mut` (`let mut`, `mut` field, `[mut]T`) | Unshared writable authority or `new` subgraphs free of `^mut` constituents | `E0510` (unacknowledged alias), `E0522` (element mode escalation), `E0520` (immutable/`ref`) |
| Call-scoped `mut` parameter (`fn(mut p: T)`) | `mut` or `^mut` path under `mut path` / `\|> mut` | `E0406` (marker mismatch), `E0523`/`E0524` (call overlap) |
| Shared `^mut` (`let`/`var ^mut`, `^mut` field, `[^mut]T`) | Writable source with `^mut` acknowledgment on existing roots, or `new` `&up` closure retaining a `^mut` source | `E0510` |
| `let ref` / `var ref` | Pinned `let mut` source, non-`var` `ref` view, immutable shared object, or (`let ref` only) `new`-qualified composite / `&up(ref)` closure carrying live `ref` sources | `E0531` (`var`/`var ref` root), `E0543` (unanchored pure/immutable temporary), `E0604` (scope does not enclose `var ref`) |
| `new` target | Unbound `new`-qualified `SharedObject` expression (or exiting-scope promotion of a pinned `let mut` local or `new` parameter); chooses modes only for `new` subgraphs while preserving existing sources | `E0548`, `E0549` |

```ril
type Cell = .{ var v: int }
fn hold_view(ref c: Cell) &return(ref c) -> new .{ ref target: Cell } {
    .{ ref target: c }                        -- OK: new wrapper records '&return(ref c)'
}
let mut cell = Cell.{ v: 1 }
let ref wrapped = hold_view(ref cell)
assert(wrapped.target.v == 1)
cell.v = 2
assert(cell.v == 2)
-- let mut box = .{ var ref slot: cell }      -- Error [E0357]: 'ref' slot requires 'ref' expression
```

- `var ref` reassignments and `[ref]T` / `[K: ref V]` / `.{ [var] ref f: T }` slots require `ref`-mode expressions (`E0357`). Writing a local live or temporary `ref` view into an existing mutable `ref` slot fails `E0531` / `E0604` / `E0607`.

### Bidirectional Expression Checking

- **Synthesis & Checking (`K-EXPR`)**: Operands evaluate and check left-to-right.
  - Contextual expected types propagate inward to empty array/map literals (`[]`), anonymous closures (`\x -> ...`), sum constructors (`Ok(1)` under `!<int, str>`), and `if`/`match` arms (`E0344` if required type/static-value instantiation or fixed storage remains undetermined).

#### Anonymous Generalization and Fixed Storage

```ril
let identity = \x -> x
let read_id  = \r -> r.id
assert(identity(42) == 42 && identity("ril") == "ril")
assert(read_id(.{ id: 1, name: "a" }) + read_id(.{ id: 2, ok: true }) == 3)
-- var poly_slot = \x -> x              -- Error [E0344]: reassignable storage requires a fixed concrete type
```

- **Local generalization (`K-ANON`)**: Pure anonymous functions bound by local `let` generalize unresolved unconstrained parameters and open record-tail constraints, instantiating independently at each call site.
- **Multi-`?` error join**: When an unannotated closure has multiple `?` sites over `!<_, E_i>`, its inferred error type is the unique greatest sum $E_{\max} \in \{E_i\}$ under $\preceq_{\text{sum}}$ (`E0344` if none dominates and no contextual `CallableType` supplies the target).
- **Fixed concrete storage**: `var` slots, array/map elements, record fields, and escaping runtime values require fixed concrete schemas (`E0344`).

### Structural Joins and Normal Completion

- **K-JOIN**: Branches that never complete normally (`never` from `return`, `recur(...)`, `panic`, `?`, `...`) contribute their prior side effects and obligations without constraining the join result type. Normally completing branches must join to a common type (`E0351` on incompatible types).
- **K-TYPE-RESULT**: In `TypeFunctionExpr` bodies, a `type` function returns either `Type<U>` (different static branches may return distinct well-formed types; under symbolic arguments, runtime symbols cannot switch the underlying erased base type `Erase(U)` across `if`/`match`, `E0814`) or an erased scalar `Erased(B)` (`int`, `bool`, `str`, `bytes`). Closed evaluation yields the selected branch's concrete result.

### Generic Type Facts and Definition Checking

- **K-GEN**: Generic function bodies typecheck once at definition time against all admitted instantiations (`E0301` on unproved operations).
- **K-GEN-MATCH**: Transparent unguarded type-pattern decision trees (`\T -> match <T> { <int> | <f64> -> <T>; _ -> <never> }`) supply path-specific positive and negative type facts to constrained generic bodies.

### Authority, Calls, and Provenance Operations

- **K-CALL**: Call preparation evaluates explicit arguments left-to-right (then omitted defaults and parameter guards) and freezes the call-entry reachability graph.
  - It consumes any linear `ctl(...)` argument (`E0549` on reuse), checks aliasing exclusivity (`E0523`, `E0524`), and instantiates return sources (`ref(x)`, `^mut(x)`, `&return(...)`).
- **Pure Constant Sources**: Reading module/`sub`-level pure immutable constants (`let` or ordinary-valued `meta let`) introduces **zero** `&up` state or capture obligations.

### Recursive Summaries and Non-Circular Inference

- **K-FIX**: Mutually recursive functions and `via` mode families compute minimal consistent (least fixed-point) summaries over writes, captures, escapes, and unhandled effects.
  - `new` qualification, isolation, local state containment, and reachable authority use (`E0527` — e.g. self-forwarding `fn f(mut c: Cell) -> () { f(mut c) }`) require non-circular proofs.

### Phase Checking and Static Evaluation

- **K-PHASE** (Two-Layer, Two-Exit Static Model):
  - **Exit A (`MetaValue`: `meta fn` / `meta let` -> materialized runtime values)** and **Exit B (`TypeEval`: erased `type` functions -> zero-runtime-cost types, refinements, singletons, and contracts)** run under the root step budget (`E0811` exhaustion; `E0830` failed `assert`; `E0831` `panic` or arithmetic defect). Any `E0811`/`E0830`/`E0831` hard-aborts compilation and never folds to `false`/`unsat`.
  - **Strict layer isolation (`E0810`, `E0814`, `E0817`)**: Static-layer code never calls runtime `fn` (`E0810`); runtime code never calls erased `type` functions directly (`E0810`) and bridges into the static layer only via return types (`-> n`, `-> In<k, m>`) and `where ->` postconditions. Inside symbolic `type` functions, calls to `meta fn` require compile-time constant arguments (`E0814`), recursion cycles (`E0313`) and `panic`/`assert` (`E0810`) are prohibited, and erased `0`-quantity indices cannot appear in runtime expressions or runtime refinement patterns (`E0817`).
  - Runtime values and storage cannot hold `Type<T>` values (`E0816`). `meta fn` returns, `meta let` constants, and `meta(...)` attributes must be type-value-free (`E0812` / `E0816`), callable-free (`E0816`), erased-symbol-free (`E0816`), and must-consume-resource-free (`E0816`) deeply immutable values (`E0813` on `@Eff` / `&State` on `meta fn`). `ctl` declarations, `ctl` operations, `ctl` handlers, and `Ctl::unwind` are prohibited in `TypeEval` and `MetaValue` (`E0810`).
  - Runtime code enters compile-time evaluation (Exit A) explicitly via `meta expr` / `meta { ... }` (`E0810` on unprefixed runtime calls to `meta fn` or nested `meta` inside static layers; `E0814` on outer runtime locals or non-static arguments). A `meta` expression evaluates at compile time to a deeply immutable snapshot with `new` stripped (`E0520` on `let mut`; use `clone(...)` for a mutable copy), forbids escaping `Type<T>`, callables, must-consume resources, or live-mode containers (`E0816`), and acts as a control-transfer barrier (`E0707`). First-class runtime references to a `meta fn` fail `E0810`.

```ril
meta fn build_lookup(scale: int) -> []int {
    [1 * scale, 2 * scale, 3 * scale]
}
-- meta let BAD_FN = \x: int -> x      -- Error [E0816]: callable cannot escape 'meta let'

fn sample(i: int) -> new ?int {
    let table = meta build_lookup(10)      -- OK: compile-time evaluated immutable []int snapshot
    -- let bare = build_lookup(10)         -- Error [E0810]: calling 'meta fn' in runtime code requires 'meta'
    -- let mut bad = meta build_lookup(10) -- Error [E0520]: compile-time 'meta' strips 'new' qualification
    -- let fn_ref = build_lookup           -- Error [E0810]: 'meta fn' is not a runtime function value
    table?[i]
}
assert(sample(1) == Some(20))
```

### Semantic Interfaces and Diagnostic Boundaries

```ril
type Cell = .{ var v: int }
type Pair = .{ var mut first: [^mut]Cell, second: Cell }

fn freeze_after_replace(new p: Pair) -> new Pair {
    p.first = []                        -- Replaced edge drops its call-entry freeze requirement
    p                                   -- Exiting-scope promotion returns 'new Pair'
}

let mut a = Cell.{ v: 1 }
let b = Cell.{ v: 2 }
let out = freeze_after_replace(Pair.{ first: [^mut a], second: b })
a.v = 9
assert(len(out.first) == 0 && out.second.v == 2 && a.v == 9)
```

- **Module interface (`K-IFACE`)**: Exports erased base `shape` signatures separately from normalized refinement/contract predicates (allowing contravariant plain/`ref` parameter and entry-`where` weakening, invariant `mut`/`^mut` parameter and `^mut` return matching, covariant return and exit-`where ->` tightening, bidirectional public `type` alias/invariant/predicate equivalence, and monotonic `@diverge` tightening under `E0552`), labels and defaults, `via` joint mode summaries, effect op kinds (`fn` vs. `ctl`), `no_ctl` constraints on open `@` callbacks invoked inside `defer` or `fn` handler arms, and value-vs-`SharedObject` / must-consume status across `sub`/`pkg`-sealed representation boundaries (changing a sealed `pub` nominal or sum type between value and shared-object, or between ordinary and must-consume, fails `E0552`). `.rili` interfaces separate three fingerprints—`abi_hash` (runtime/type ABI excluding `meta fn` bodies), `eval_hash` plus per-item `eval_items` (transitive static evaluation closures), and `codegen_abi_hash` (native layout/calling convention)—and carry a content-addressed `blobs` table for `pub` declarative resources with source paths stripped to `"blob:<sha256>"`.
- **Path-level contracts**: Return and storage metadata maps `new`/existing subgraphs, concrete effects/state of open `@`/`&`/`@&` callables, and callable snapshot contracts to nested member/element paths and branch alternatives across generics, storage, and module boundaries.
- **Freeze-requirement tracking**: Freezing a `new` (or `via`-instantiated `new`) input records which call-entry subgraphs must be freezable; an edge definitely replaced before the freeze drops that entry requirement and checks the replacement at the freeze point.
- **Callback propagation**: Passing or returning callables preserves their argument provenance and snapshot contracts across module boundaries and indirect calls, checked even when results are discarded.

---

## Diagnostic Error Codes Summary

### Source Text, Identifiers, and Syntax

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0101`** | [`InvalidIdentifierCasingError`](#identifiers-and-casing-invariants) |
| **`E0102`** | [`MalformedIdentifierSyntaxError`](#identifiers-and-casing-invariants) |
| **`E0103`** | [`PatternCasingCollisionError`](#identifiers-and-casing-invariants) |
| **`E0104`** | [`InvalidSourceEncodingError`](#character-set-and-encoding) |
| **`E0105`** | [`InvalidSourceCharacterError`](#character-set-and-encoding) |
| **`E0107`** | [`UnterminatedStringLiteralError`](#text-and-byte-literals) |
| **`E0108`** | [`InvalidEscapeSequenceError`](#text-and-byte-literals) |
| **`E0109`** | [`InvalidUnicodeScalarError`](#text-and-byte-literals) |
| **`E0110`** | [`InvalidByteLiteralError`](#text-and-byte-literals) |
| **`E0111`** | [`MalformedNumericLiteralError`](#numeric-literals) |
| **`E0112`** | [`MalformedInterpolationError`](#text-and-byte-literals) |
| **`E0113`** | [`ReservedIdentifierError`](#keywords) |
| **`E0120`** | [`UnexpectedTokenError`](#syntactic-diagnostic-conditions) |
| **`E0121`** | [`UnexpectedEndOfSourceError`](#syntactic-diagnostic-conditions) |
| **`E0122`** | [`UnclosedDelimiterError`](#syntactic-diagnostic-conditions) |
| **`E0123`** | [`MismatchedDelimiterError`](#syntactic-diagnostic-conditions) |
| **`E0124`** | [`MissingTokenError`](#syntactic-diagnostic-conditions) |

### Names, Initialization, and Field Identity

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0201`** | [`PrivateItemAccessError`](#module-imports-and-visibility) |
| **`E0202`** | [`TopLevelSideEffectError`](#modules-and-compilation-units) |
| **`E0203`** | [`DuplicateDeclarationError`](#identifiers-and-casing-invariants) |
| **`E0204`** | [`UnresolvedIdentifierError`](#identifiers-and-casing-invariants) |
| **`E0205`** | [`QuestionMarkOutsideFunctionError`](#pipeline-and-fallible-operators) |
| **`E0206`** | [`AmbiguousConstructorError`](#identifiers-and-casing-invariants) |
| **`E0207`** | [`UseBeforeInitializationError`](#block-expressions-and-local-declarations) |
| **`E0208`** | [`ModuleNotFoundError`](#module-imports-and-visibility) |
| **`E0209`** | [`UnresolvedModuleMemberError`](#module-imports-and-visibility) |
| **`E0210`** | [`DuplicateFieldError`](#record-types-and-open-record-tails) |
| **`E0212`** | [`OverlappingRowFieldError`](#record-types-and-open-record-tails) |
| **`E0213`** | [`ConflictingVariantSpreadError`](#sum-variant-spreading-and-subset-conversion) |

### Types, Expressions, Generics, and Patterns

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0301`** | [`TypeMismatchError`](#diagnostic-classification) |
| **`E0302`** | [`UnexpectedFieldError`](#record-types-and-open-record-tails) |
| **`E0303`** | [`NonExhaustiveMatchError`](#pattern-matching) |
| **`E0305`** | [`NominalTypeMismatchError`](#nominal-types-type-aliases-and-representation-visibility) |
| **`E0306`** | [`TypeKindMismatchError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0307`** | [`MissingFieldError`](#record-types-and-open-record-tails) |
| **`E0308`** | [`OpaqueBoundaryViolationError`](#nominal-types-type-aliases-and-representation-visibility) |
| **`E0310`** | [`InvalidatedNarrowingAccessError`](#flow-sensitive-type-narrowing) |
| **`E0311`** | [`ContradictoryNarrowingError`](#flow-sensitive-type-narrowing) |
| **`E0312`** | [`TupleIndexOutOfBoundsError`](#array-map-set-and-tuple-types) |
| **`E0313`** | [`CyclicTypeAliasError`](#type-equivalence-and-recursive-types) |
| **`E0314`** | [`ArityMismatchError`](#parameter-modes-caller-obligations-and-defaults) |
| **`E0315`** | [`EscapingLocalNominalTypeError`](#block-expressions-and-local-declarations) |
| **`E0316`** | [`NonTrailingDefaultGenericParamError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0317`** | [`FunctionDefaultGenericProhibitedError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0318`** | [`UntaggedUnionTypeError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0319`** | [`BareTypeInExpressionContextError`](#static-type-values-and-type-quotation) |
| **`E0320`** | [`ForwardTypeDefaultReferenceError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0321`** | [`NormallyCompletingElseError`](#let-else-bindings) |
| **`E0322`** | [`WildcardExpressionError`](#identifiers-and-casing-invariants) |
| **`E0323`** | [`InvalidStaticValueParamError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0324`** | [`DynamicRecordIndexProhibitedError`](#record-types-and-open-record-tails) |
| **`E0325`** | [`DuplicateArgumentError`](#default-parameters-and-named-arguments) |
| **`E0326`** | [`LiteralOutOfRangeError`](#numeric-literals) |
| **`E0327`** | [`UnsupportedOperandTypeError`](#arithmetic-bitwise-relational-and-logical-operators) |
| **`E0328`** | [`InvalidCollectionKeyTypeError`](#arithmetic-bitwise-relational-and-logical-operators) |
| **`E0330`** | [`BareEffectTypeAliasError`](#type-definition-boundaries) |
| **`E0331`** | [`BareStateAnnotationTypeAliasError`](#type-definition-boundaries) |
| **`E0332`** | [`VariantEffectOrStateError`](#type-definition-boundaries) |
| **`E0333`** | [`FieldEffectOrStateError`](#type-definition-boundaries) |
| **`E0334`** | [`GenericEffectOrStateConstraintError`](#type-definition-boundaries) |
| **`E0335`** | [`TypeFunctionEffectOrStateError`](#type-definition-boundaries) |
| **`E0336`** | [`UnknownFieldError`](#record-types-and-open-record-tails) |
| **`E0337`** | [`InvalidMemberProjectionError`](#indexing-slicing-and-static-field-projection); [Anonymous Functions, Trailing Closures, and Projection Accessors](#anonymous-functions-trailing-closures-and-projection-accessors) |
| **`E0338`** | [`NonCallableInvocationError`](#default-parameters-and-named-arguments) |
| **`E0339`** | [`UnknownNamedArgumentError`](#default-parameters-and-named-arguments) |
| **`E0340`** | [`GenericArityMismatchError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0341`** | [`InvalidMappedRecordKeyTypeError`](#static-introspection) |
| **`E0344`** | [`InsufficientTypeInformationError`](#generic-parameters-defaults-and-static-kinds); [Anonymous Generalization and Fixed Storage](#anonymous-generalization-and-fixed-storage) |
| **`E0345`** | [`PartialPatternBindingError`](#let-else-bindings) |
| **`E0346`** | [`OrPatternBindingMismatchError`](#pattern-matching) |
| **`E0347`** | [`DuplicatePatternBindingError`](#pattern-matching) |
| **`E0348`** | [`InvalidRangePatternError`](#pattern-matching) |
| **`E0349`** | [`InvalidPatternExpressionError`](#pattern-matching) |
| **`E0350`** | [`NonBooleanConditionError`](#conditional-and-loop-expressions) |
| **`E0351`** | [`IncompatibleBranchTypesError`](#structural-joins-and-normal-completion) |
| **`E0352`** | [`InvalidIndexTargetError`](#indexing-slicing-and-static-field-projection) |
| **`E0356`** | [`InvalidMemberModeError`](#array-map-set-and-tuple-types) |
| **`E0357`** | [`IncompatibleMemberModeError`](#record-types-and-open-record-tails); [Member Modes and Implicit Schema Parameters](#member-modes-and-implicit-schema-parameters) |
| **`E0358`** | [`InvalidFieldsTargetError`](#static-introspection) |
| **`E0359`** | [`InvalidFieldDefaultPlacementError`](#record-types-and-open-record-tails) |
| **`E0360`** | [`UnfinishedExpressionHoleError`](#expression-grammar-and-precedence) |
| **`E0361`** | [`DivisionOrShiftDomainError`](#arithmetic-bitwise-relational-and-logical-operators) |
| **`E0362`** | [`UnprovedBoundsError`](#indexing-slicing-and-static-field-projection) |
| **`E0363`** | [`NonStableDependencyPathError`](#static-refinements-termination-and-the-layered-proof-solver) |

### Parameters, Argument Modes, and Defaults

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0401`** | [`ValueTypeReferenceParameterError`](#value-types) |
| **`E0402`** | [`ValueTypeReferenceModeError`](#value-types) |
| **`E0403`** | [`VarParameterProhibitedError`](#parameter-modes-caller-obligations-and-defaults) |
| **`E0404`** | [`MutableParameterDefaultProhibitedError`](#default-parameters-and-named-arguments); [Record Types and Open Record Tails](#record-types-and-open-record-tails) |
| **`E0405`** | [`MissingArgumentModeMarkerError`](#parameter-modes-caller-obligations-and-defaults) |
| **`E0406`** | [`InvalidArgumentModeError`](#parameter-modes-caller-obligations-and-defaults) |
| **`E0407`** | [`CallableParameterModeMismatchError`](#callable-compatibility) |
| **`E0408`** | [`InvalidDefaultParameterReferenceError`](#default-parameters-and-named-arguments); [Record Types and Open Record Tails](#record-types-and-open-record-tails) |
| **`E0409`** | [`ImpureParameterDefaultError`](#default-parameters-and-named-arguments); [Record Types and Open Record Tails](#record-types-and-open-record-tails) |
| **`E0410`** | [`InvalidMutableArgumentTargetError`](#parameter-modes-caller-obligations-and-defaults) |
| **`E0411`** | [`InvalidNewParameterError`](#parameter-modes-caller-obligations-and-defaults) |
| **`E0412`** | [`InvalidModeInferencePlacementError`](#access-mode-inference-with-via-and-infer) |

### Bindings, State, Access Modes, and Deferred Cleanup

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0501`** | [`ImmutableReassignmentError`](#binding-modes-and-storage-matrix) |
| **`E0502`** | [`PinnedBindingReassignmentError`](#binding-modes-and-storage-matrix) |
| **`E0503`** | [`InvalidAssignmentTargetError`](#record-construction-and-assignments) |
| **`E0510`** | [`MissingStateAnnotationError`](#mandatory-signature-inference-and-completion) |
| **`E0520`** | [`UnauthorizedMutationError`](#exclusivity-and-authority-escalation-matrix) |
| **`E0521`** | [`InvalidPatternMutableBindingError`](#exclusivity-and-authority-escalation-matrix) |
| **`E0522`** | [`InvalidContainerElementModeError`](#exclusivity-and-authority-escalation-matrix) |
| **`E0523`** | [`MutMutAliasingConflictError`](#exclusivity-and-authority-escalation-matrix) |
| **`E0524`** | [`ReadMutAliasingHazardError`](#exclusivity-and-authority-escalation-matrix) |
| **`E0527`** | [`UnusedAuthorityError`](#reachable-authority-use) |
| **`E0528`** | [`InvalidReturnAuthorityError`](#exclusivity-and-authority-escalation-matrix) |
| **`E0529`** | [`ExcessiveStateAnnotationError`](#local-state-containment-parameter-mutation-and-sharing) |
| **`E0530`** | [`IllegalNonClonableAuthorityError`](#deep-immutability) |
| **`E0531`** | [`InvalidRefSourceError`](#subtyping-reception-and-callable-compatibility) |
| **`E0532`** | [`ReassignableExclusiveBindingError`](#deferred-cleanup-statements-defer) |
| **`E0533`** | [`AliasedNarrowingHazardError`](#flow-sensitive-type-narrowing) |
| **`E0534`** | [`CallableSignatureMismatchError`](#callable-compatibility) |
| **`E0535`** | [`CannotFreezeValueError`](#deep-immutability) |
| **`E0536`** | [`InvalidDeriveInputError`](#functional-updates-via-derive) |
| **`E0537`** | [`LiveCollectionInvalidationError`](#indexing-slicing-and-static-field-projection) |
| **`E0538`** | [`InvalidStateClauseError`](#state-groups-and-captured-layers) |
| **`E0543`** | [`UnanchoredRefSourceError`](#subtyping-reception-and-callable-compatibility) |
| **`E0544`** | [`MissingInferredFunctionAnnotationError`](#mandatory-signature-inference-and-completion); [Static Proofs](#static-refinements-termination-and-the-layered-proof-solver) |
| **`E0545`** | [`InvalidReturnSourceError`](#return-construction-access-modes-and-sources) |
| **`E0546`** | [`InvalidNewReturnError`](#return-construction-access-modes-and-sources) |
| **`E0547`** | [`InvalidOpenEffectOrStatePlacementError`](#closed-open-and-polymorphic-effect-and-state-sets); [Effect Declarations and Handlers](#effect-declarations-and-handlers) |
| **`E0548`** | [`InvalidNewSourceError`](#parameter-modes-caller-obligations-and-defaults) |
| **`E0549`** | [`UseAfterNewHandoffError`](#new-qualified-locals-and-mode-preserving-reception) |
| **`E0550`** | [`RedundantModeViaError`](#inference-domains-and-signature-completion) |
| **`E0551`** | [`InvalidPatternDecompositionError`](#pattern-matching) |
| **`E0552`** | [`IncompatibleInferredInterfaceError`](#inferred-interfaces-and-callable-families) |

### Effects, Continuations, and Escape

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0604`** | [`ScopedValueEscapeError`](#deferred-cleanup-statements-defer); [Effect Declarations and Handlers](#effect-declarations-and-handlers) |
| **`E0607`** | [`DerivedEscapeError`](#functional-updates-via-derive) |
| **`E0608`** | [`PanicIsolationViolationError`](#panic-recovery-with-panicrecover) |
| **`E0612`** | [`UnhandledEffectError`](#effect-declarations-and-handlers) |
| **`E0613`** | [`ValueEffectAnnotationError`](#type-definition-boundaries) |
| **`E0616`** | [`DisallowedControlEffectError`](#deferred-cleanup-statements-defer); [Effect Declarations and Handlers](#effect-declarations-and-handlers) |
| **`E0618`** | [`UnhandledLocalEffectError`](#block-expressions-and-local-declarations) |
| **`E0620`** | [`InvalidEffectLabelError`](#built-in-system-effect) |
| **`E0621`** | [`InvalidHandlerTargetError`](#effect-declarations-and-handlers) |
| **`E0622`** | [`DuplicateHandlerOperationError`](#effect-declarations-and-handlers) |
| **`E0623`** | [`EffectOperationKindMismatchError`](#effect-declarations-and-handlers) |
| **`E0625`** | [`UnconsumedLinearValueError`](#mandatory-inspection-of-fallible-results-and-must-consume-linear-values); [Effect Declarations and Handlers](#effect-declarations-and-handlers) |
| **`E0626`** | [`UnusedEffectError`](#effect-declarations-and-handlers) |
| **`E0627`** | [`DeferPanicProhibitedError`](#deferred-cleanup-statements-defer) |

### Declaration Contexts, Control Flow, and Fallible Values

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0701`** | [`ChainedAssignmentProhibitedError`](#record-construction-and-assignments) |
| **`E0702`** | [`InvalidWhereItemError`](#block-expressions-and-local-declarations) |
| **`E0703`** | [`IllegalSequentialDeclarationError`](#block-expressions-and-local-declarations) |
| **`E0704`** | [`InvalidSignatureWhereItemError`](#dual-tier-where-invariants) |
| **`E0705`** | [`DownwardScopeReferenceError`](#dual-tier-where-invariants) |
| **`E0706`** | [`SignatureTypeNotInSignatureWhereError`](#dual-tier-where-invariants) |
| **`E0707`** | [`InvalidControlTransferContextError`](#conditional-and-loop-expressions) |
| **`E0708`** | [`InvalidMetadataPlacementError`](#declaration-metadata-attributes) |
| **`E0712`** | [`InvalidPropagationOperandError`](#pipeline-and-fallible-operators) |
| **`E0713`** | [`IncompatiblePropagationTargetError`](#pipeline-and-fallible-operators) |
| **`E0714`** | [`InvalidFallbackOperandError`](#pipeline-and-fallible-operators) |
| **`E0715`** | [`InvalidSafeAccessReceiverError`](#pipeline-and-fallible-operators) |
| **`E0720`** | [`UnusedFallibleResultError`](#mandatory-inspection-of-fallible-results-and-must-consume-linear-values) |

### Static Computation

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0810`** | [`CallFamilyViolationError`](#disjoint-call-families-and-branch-pruning) |
| **`E0811`** | [`CompileTimeBudgetExceededError`](#pure-type-functions-and-result-restrictions) |
| **`E0812`** | [`TypeValueReturnProhibitedError`](#pure-type-functions-and-result-restrictions) |
| **`E0813`** | [`ImpureMetaFnError`](#pure-type-functions-and-result-restrictions) |
| **`E0814`** | [`StaticValueRequiredError`](#generic-parameters-defaults-and-static-kinds) |
| **`E0815`** | [`InvalidStaticValueError`](#disjoint-call-families-and-branch-pruning) |
| **`E0816`** | [`RuntimeTypeValueProhibitedError`](#pure-type-functions-and-result-restrictions) |
| **`E0817`** | [`ErasedIndexInRuntimeContextError`](#static-refinements-termination-and-the-layered-proof-solver) |
| **`E0830`** | [`StaticAssertionFailedError`](#pure-type-functions-and-result-restrictions) |
| **`E0831`** | [`StaticEvaluationPanicError`](#pure-type-functions-and-result-restrictions) |
| **`E0832`** | [`CompileErrorDiagnostic`](#built-in-foundational-operations) |

### Module Forms and Entry Points

| Code | Diagnostic and defining rule |
| :---: | :--- |
| **`E0902`** | [`MissingDeclarationBodyError`](#named-function-declarations-and-contrast-matrix) |
| **`E0903`** | [`MissingEntryPointError`](#program-entry-point) |
| **`E0904`** | [`InvalidEntryPointError`](#program-entry-point) |
| **`E0905`** | [`RootUnitExportProhibitedError`](#modules-and-compilation-units) |
| **`E0906`** | [`TopLevelMutableStateProhibitedError`](#modules-and-compilation-units) |
| **`E0909`** | [`BuiltinSignatureMismatchError`](#named-function-declarations-and-contrast-matrix) |
| **`E0910`** | [`ExportedVisibilityLeakError`](#module-imports-and-visibility) |
