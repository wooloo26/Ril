# The Ril Language Specification

**Version:** 0.1.0  
**Status:** Canonical Reference Specification  
**Format:** Code-First Normative Document  

---

## Overview and Document Conventions

This specification defines Ril's syntax, static semantics, access modes, state and provenance tracking, one-shot algebraic effects, deferred cleanup, abstract-machine execution, package targets, and diagnostic error codes. For a concise, code-first guide to Ril's core concepts and programming paradigms, see [PARADIGMS.md](PARADIGMS.md).

- **Normative force**: Grammar productions, rule tables, and inline code comments (`-- OK`, `-- Error [EXXXX]`, `-- Panics`) are normative. **Must** / **must not** state requirements; **may** permits an alternative.
- **Snippets**: Every ```` ```ril ```` block is a self-contained, type- and access-checked normative example unless prefixed with `-- File:` (module file) or `-- Context:` (imports an earlier `-- File:` block). Commented `-- ... -- Error [EXXXX]` lines specify rejected forms.

| Concept | Ril meaning |
| :--- | :--- |
| Slot vs. access mode | `let` (fixed/pinned) and `var` (reassignable) govern slot replacement; immutable (unmarked), `ref`, `mut`, `^mut`, and `new` govern access authority |
| Provenance & `new` | `new` marks unbound newly constructed `Writable` graphs (plus exiting-scope promotion of pinned `let mut` locals, `new` parameters, and single-capturer closures at block/function exit); `-> new(...)` records contained existing live (`ref`/`^mut`) sources, `-> via(...)` names forwarded `via` sources, while non-writable values return plain `T` |
| Value vs. shared object | `bool`, `int`, `f32`, `f64`, `str`, `bytes`, `()`, `never`, unit nominals, pure-tag sums, and nominal wrappers over value types copy by value; records, nonempty tuples, collections, payload sums, and wrappers over shared objects have automatically reclaimed object identity (`Writable(T)` distinguishes types capable of mutation from deeply immutable records/nominals) |
| Records & constructors | Anonymous records and record type aliases attach `.{...}` (`Alias.{ id: 1 }`); sum variants are default-qualified (`Shape::Rect(10.0, 20.0)`; prelude `Ok(42)`, `Some(x)`) with tight `(...)`; payload nominal types wrap via tight `::(...)` (`UserId::(42)`, `User::(.{ id: 1 })`) |
| Type forms | Transparent aliases (`type A = B`), erased type functions (`type fn F<...> -> Ret { ... }`, including `-> [linear] type[(sub\|pkg)] nom \| sum` and mapped sums `<sum { ... }>`), and closed type sets (`Orderable`); erased nominal types (`type nom A(B)` / `type nom A`) and sums (`type sum S { ... }`, including type-indexed GADT variants `Case(...) -> S<...>`); unified outer `sub`/`pkg` representation visibility (`type(sub) nom A(B)`, `type(sub) sum S { ... }`); must-consume `linear` types (`linear type nom` / `linear type sum`); zero-overhead refinements (`\|>`), ranges (`0..n`), sized arrays (`[n]T`), literal unions, Sigma records, and nominal invariants |
| Reachable authority use | `var` requires slot replacement, `mut` requires writable use, `^mut` parameters require surviving retention, and named effect/state clauses must be minimal (`E0527`, `E0529`, `E0626`) |
| `where` & static layer | Two static exits: `meta fn`/`meta let` materialize compile-time constants (`meta expr`/`meta if`/`meta match`/`meta recur`), while erased `type` functions compute types and zero-cost refinement predicates. Braceless `where` hoists local helpers and contract/termination clauses (`where recur(...)`) |
| Purity, effects & defects | Purity excludes outward effects and non-pure state obligations; `eff` separates direct `fn` ops from one-shot algebraic `@ctl` ops, `with fn` and `@with(...)` compose reusable scoped handlers, `@io` is the built-in system effect, and defects unwind active `defer` statements LIFO |

### Ril at a Glance

```ril
type Cell = .{ var count: int }
eff Clock { fn now_ms() -> int }

-- Access modes flow through generic calls ('via') and return provenance ('-> new(...)', '-> via(...)').
fn relay<T>(via x: T) -> via(x) T { let via y = x; y }
mut fn bump(mut c: Cell) -> () { c.count += 1 }
^mut fn share_in_list(^mut c: Cell) -> new(^mut c) [^mut; 1]Cell { [^mut c] }
ref fn stamp(ref c: Cell) @Clock -> str { "{Clock::now_ms()}:{c.count}" }

fn demo() -> str {
    let mut cell = Cell.{ var count: 1 }           -- Unshared writable 'new'-qualified local
    bump(mut cell)                             -- Call-scoped write; explicit 'mut' marker
    let mut shared = share_in_list(^mut cell)  -- Unshared 'new' sized list holding shared '^mut' cell
    shared[0].count += 1                       -- Proved in-bounds by '[^mut; 1]Cell'; updates 'cell.count' to 3

    let snap = clone(ref cell)                 -- Isolated deeply immutable snapshot
    let mut next = relay({
        let mut staged = Cell.{ var count: snap.count }
        bump(mut staged)                       -- Confined local write before exiting-scope promotion
        staged                                 -- Promotes to unbound 'new Cell' on block exit
    })
    bump(mut next)                             -- Updates 'next.count' to 5

    with Clock::now_ms = \-> 1700              -- Statement-level effect handler (dynamic stack dispatch)
    "{snap.count}/{stamp(ref next)}"           -- "3/1700:5"
}
```

| Mode | Meaning | Write? | Aliases? |
| :---: | :--- | :---: | :--- |
| *(plain)* | Deeply immutable snapshot or value copy | No | Freely aliased; zero live writers |
| `ref` | Live read-only view | No | Observes a live or immutable object |
| `mut` | Unshared writable (or call-scoped write) | Yes | No overlapping writes or reads during call |
| `^mut` | Shared writable | Yes | Explicitly acknowledged surviving shared writers |
| `new` | Unbound newly constructed `Writable` subgraph | Target chooses | No outside aliases into `new` subgraph; promoted on scope exit |

---

## Table of Contents

| # | Chapter | Scope |
| :---: | :--- | :--- |
| 1 | [Overview and Document Conventions](#overview-and-document-conventions) | Normative conventions, core mental model, and [Ril at a Glance](#ril-at-a-glance) |
| 2 | [Conformance, Abstract Machine, and Failure Model](#conformance-abstract-machine-and-failure-model) | EBNF notation, conformance, evaluation order, memory model, purity, and failure boundaries |
| 3 | [Lexical Structure and Source Layout](#lexical-structure-and-source-layout) | UTF-8 source text, `--` comments, layout, casing invariants, keywords, and literals |
| 4 | [Type System and Representation Visibility](#type-system-and-representation-visibility) | Values vs. shared objects, records, collections, sums, nominals, `sub`/`pkg`, `linear`, refinements, subtyping, and generics |
| 5 | [Bindings, Expressions, Control Flow, and Pattern Matching](#bindings-expressions-control-flow-and-pattern-matching) | `let`/`var`, operators, indexing/slicing, pipelines, spread/assignment, blocks, `if`/`recur`/`match`, and narrowing |
| 6 | [Functions, Closures, and Callables](#functions-closures-and-callables) | Named `fn`s, dual-tier `where`, parameters/defaults, return provenance, callable types, and closures |
| 7 | [Access Modes, State, and Provenance](#access-modes-state-and-provenance) | Deep immutability/`clone`, `new` promotion, reachable authority, `&up`/state clauses, exclusivity, `via`, and `derive` |
| 8 | [Effects, Continuations, Deferred Cleanup, and Linear Obligations](#effects-continuations-deferred-cleanup-and-linear-obligations) | `eff` (`fn`/`@ctl`), `with` / `with fn` / `@with`, `@io`, `defer`, mandatory `!<T, E>` & linear consumption, and `Panic::recover` |
| 9 | [Static Computation, Refinements, and Introspection](#static-computation-refinements-and-introspection) | `fn`/`meta`/`type` phases, refinements, static proof guarantees, termination, `type<T>`, `meta match`/`meta recur`, `Meta`, and `meta[...]` |
| 10 | [Modules, Packages, Visibility, and Prelude](#modules-packages-visibility-and-prelude) | Acyclic module DAG, imports/`pub`/`pkg`/`sub`, `Meta::embed_*`, `main`, interface compatibility, and prelude primitives |
| 11 | [Diagnostic Error Codes Summary](#diagnostic-error-codes-summary) | Complete canonical index of all 171 `E0xxx` diagnostics |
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
let _: bool = total == 7 && trace == [1, 2, 3]
```

| Memory property | Requirement |
| :--- | :--- |
| Automatic reclamation & `@no(gc)` coexistence | Unreachable heap-allocated shared-object graphs, including cycles, are reclaimed automatically without executing user code; `@no(gc)` scopes eliminate GC allocation via flat stack values, lexical arenas, and linear buffers and mix freely with GC code in the same program without function coloring |
| Location-independent identity | Object identity, aliasing, and active `ref`/`mut`/`^mut` relations are independent of physical memory layout or relocation |
| Deterministic cleanup | `defer` executes deterministically on scope exit and unwinding, independent of automatic reclamation; object liveness grants no write authority |

### Failure Model and Purity

```ril
fn parse_port(s: str) -> !<int, str> {
    if s == "" { Err("empty port") } else { Ok(8080) }
}

fn connect_port(raw: str) -> !<int, str> {
    let port = parse_port(raw)?        -- OK: propagates Err
    Ok(port)
}
-- parse_port("80")                    -- Error [E0720]: uninspected Result
```

1. **Fallible results (`!<T, E>` / `Result<T, E>` and `?T` / `Option<T>`)**: Expected domain failures are values. Every `Result` must be inspected, matched, or propagated via `?` (`E0720`).
2. **Defects (`panic` / `Test::assert`)**: Trigger deterministic LIFO unwinding of active `defer` statements without requiring explicit source-level signature annotations. `Panic::recover` (in prelude `Core::Panic`) isolates panics as `!<T, Panic::Report>`. `defer` bodies carry implicit `@no(ctl, panic)` (`E0628`).
3. **Observational purity**: A callable with no writable parameters (`mut`/`^mut`), empty outward effects, and empty outward state obligations (`&up(...)`, `&env`) after local containment is observationally pure (deterministic, free of host I/O and external mutation). `never` denotes computations that never complete normally.
4. **Implicit behavioral analysis (`@gc`, `@alloc`, `@ctl`, `@block`, `@panic`, `@abort`, `@diverge`) and `@no(...)` contracts**: Interprocedural analysis infers implicit behavioral properties without requiring source-level coloring on ordinary functions:
   - `@gc`: reachable GC heap allocations, unproved `int` arithmetic that may require arbitrary-precision allocation outside signed 63-bit machine-integer bounds (`-2^62 ..= 2^62 - 1`), dynamic slice/string/bytes allocations, escaping mutable closures (`&up`), or resumable `@ctl` stack suspension. Non-escaping fixed-size `[N]T` scalar arrays, flat zero-GC composites (`Record`, `Tuple`, `Option`, `Result`, flat `Sum`, and flat `derive` up to 512 bytes), non-escaping closures, closed pure/read-only escaping closures and read-only `@no(gc)` closure records, inline/local whole-effect `with` records, `eff fn` handlers, strictly tail-resumptive `@ctl` handlers (including with `where` helpers that do not reference `k`), abort-only `fn ... @ctl -> never` handlers, packed linear `Sys::Buffer<T>` handles (`Sys::Buffer::Element`), and flat allocations inside `Sys::Arena::{fixed, frame, scoped, in_region}` bump-region boundary functions do not trigger `@gc` and remain orthogonal to `Writable` (`-> new`) so generic code stays uncolored.
   - `@alloc`: any dynamic heap allocation, including both GC heap allocations and manual OS allocator calls (`Sys::Buffer::alloc`, `Sys::Buffer::resize`, `Sys::Arena::{create, frame, scoped}`, unvouched foreign `use` calls). Strictly ordered with `gc => alloc`: `@no(gc)` forbids GC allocation while permitting manual OS buffers/arenas, whereas `@no(alloc)` implies `@no(gc)` and forbids all dynamic allocation (while still permitting stack arrays, flat composites, and `Sys::Arena::fixed(mut backing)` over caller-owned byte storage).
   - `@ctl`: unhandled delimited `@ctl` suspension (handled locally by `with @ctl` handlers). Direct-only open effect bounds write `@.. @no(ctl)`, and polymorphic direct-only effect rows write `<@E> ... @E @no(ctl)`.
   - `@block`: synchronous OS-thread-blocking host operations (console/file/process/network/sleep intrinsics and `@io` `ffi` calls not vouched `@no(block)`).
   - `@panic`: reachable runtime panics.
   - `@abort`: developer-controllable unrecoverable aborts — runtime recursive call cycles (`recur` compiles to constant-space jumps and never overflows the stack; left shifts are statically bounded to `0..=65536` via `E0361`; implicit `@no(panic)` on `defer` statically eliminates user `defer` panics via `E0628`).
   - `@diverge`: potential non-termination via `recur` loops or recursion not proved terminating by `where recur(...)` or automatic size-change termination (SCT), unknown indirect calls, or blocking host operations.
   - **Transparent effect aliases (`eff Alias<...> = E1 + E2`)**: Effect aliases compose arbitrary user effects, `@io`, and implicit behaviors (`gc`, `alloc`, `ctl`, `block`, `panic`, `abort`, `diverge`) with `+` and expand transparently in positive (`@Alias`), negative (`@no(Alias)`), record-handler (`with Alias = rec`), and reflection (`Meta::operations(<@Alias>)`) positions; cyclic aliases fail `E0313`.
   - **Opt-in negative contracts (`@no(...)`) and explicit behavior emphasis**: Any function, `ffi` function, `eff` op, callable type, closure, file header (`@no(...)`, appearing before any non-`use` declaration; misplaced headers fail `E0120`), or `sub` header (`sub Name { @no(...); ... }`) may declare `@no(...)` over implicit behaviors, `io`, user effects, effect aliases, or `all` (forbidding all implicit behaviors and effects; invalid labels fail `E0620`; file and `sub` contracts are monotonically inherited by nested `sub`s and runtime members). Open callable effect bounds admit exclusions (`@.. @no(io, gc)`). Named runtime functions may also explicitly annotate `@gc`/`@alloc`/`@ctl`/`@block`/`@panic`/`@abort`/`@diverge` for emphasis (subject to `E0626` minimality and `E0628` contradiction checks). Packages may also enforce built-in lowercase `no` constraints (`gc`, `alloc`, `ctl`, `block`, `io`, `panic`, `abort`, `diverge`, or `all`; see [Packages, Targets, and Toolchain](#packages-targets-and-toolchain)) on entrypoints/exports. Violating any declared or package-level `@no(...)` contract fails `E0628` with the shortest behavioral witness path and root-cause witness label. Higher-order functions and `eff` handlers are checked at concrete call/`with` sites without function coloring.

### Runtime Failure Conditions

| Condition | Outcome |
| :--- | :--- |
| Integer `/` or `%` without static `b != 0` proof, `<<` without static `0 <= k <= 65536` proof, or `>>` without static `k >= 0` proof | Compile-time error `E0361` (prove via `NonZero` / `0..=65536` / `Nat` / `Positive` types, `if`/`recur`/`match` narrowing, or runtime guards) |
| Array/bytes/slice/map `xs[i]`, `b[i]`, `xs[i] = v`, `s[a..b]`, or `m[k]` (read or `m[k] += v`) without static bounds/membership proof | Compile-time error `E0362` (prove via `0..n`/`[n]T`/`InBounds`/`Between`/`LenEq`/`NonEmpty`/`in(k, m)`, `if`/`recur`/`match` narrowing, or use boundary `xs?[i]`/`b?[i]`/`s?[a..b]`/`m?[k]`/`Array::{first,last}`; stdlib functions with `InBounds`/`WithinLen` parameter refinements report `E0323`) |
| `if` without `else`, or `match` / guard `match` not statically exhaustive | Compile-time error `E0351`/`E0303`; solver-proved `unsat` implicit `else`, residual `match` fallthrough, block tail, and irrefutable `let` patterns introduce no `@panic`/`@abort`/`@diverge` |
| `panic(msg)`, false `Test::assert(cond)`, or false `Meta::assert(cond)` | LIFO panic unwinding at runtime (`E0830` for `Meta::assert`, `E0831` for `panic` in static evaluation) |
| Panicking or unhandled `@ctl` operation or callee inside `defer` | Compile-time error `E0628` (`defer` carries implicit `@no(ctl, panic)`, statically eliminating `defer` double-panic abort) |
| Unrecoverable runtime abort (unbounded recursive call depth or internal double-panic during unwinding) | Uncatchable process **abort** (tracked as implicit `@abort`) |

---

## Lexical Structure and Source Layout

### Character Set and Encoding

Source files must be valid UTF-8 (`E0104` on ill-formed UTF-8 or BOM). CRLF (`\r\n`) normalizes to LF (`\n`). Disallowed control characters (U+0000..U+001F except Tab U+0009 and LF U+000A, including standalone CR U+000D; plus U+007F and bidirectional override controls U+202A..U+202E, U+2066..U+2069) outside literals/comments are rejected with `E0105`.

### Comments

Ril uses single-line `--` comments. Consecutive `--` lines immediately preceding a declaration form its doc comment (supporting fenced ```` ```ril ```` examples).

```ebnf
LineComment ::= "--" { SourceChar } Newline
```

```ril
-- Invalid UTF-8 byte sequence or UTF-8 BOM at file start -> Error [E0104]
-- Control character U+0007 or bidi override outside literal -> Error [E0105]
fn neg() -> int {-1}
```

### Whitespace and Layout Rules

Spaces (` `) and tabs (`\t`) separate tokens. Bare `{ ... }` blocks (`Block`, `sub`, `with`, `eff`, `match`, `type sum`) and `where` clauses separate items with `;` or `Newline`; `( ... )`, `[ ... ]`, `.{ ... }`, and `< ... >` separate items with `,` and ignore newlines.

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
fn parse_user(raw: str) -> !<ParsedUser, str> { Ok(ParsedUser.{ name: raw }) }
fn read_label(raw: str) -> !<str, str> {
    let label = raw
        |> parse_user?
        .name
    Ok(label)
}
```

- **Line continuation**: A newline does **not** emit `Separator` when:
  - the previous token is an operator (`+`, `-`, `*`, `/`, `%`, `&`, `|`, `^`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `&&`, `||`, `|>`, `as`, `??`, `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=`, `>>=`, `->`, `:`, `,`, `.`, `?.`, `::`);
  - inside unclosed `( ... )`, `[ ... ]`, `.{ ... }`, or committed `< ... >` / `!< ... >`;
  - the next line starts with `.field` / `._` / `.[` (not `.{`), `?.field` / `?._`, `|>`, `as`, `??`, `else`, `@`, `&`, `->`, `|` (in type unions and or-patterns), or signature `where` (`use`, `with`, and `defer` never continue a preceding line; inside `{ ... }`, `where` opens `BlockWhereClause`).
- **Tight lexical attachment** (no intervening whitespace or newline):
  - Calls/constructors `f(x)`, `Ok(42)`, `Circle(f64)`; indexing `xs[i]`, `xs?[i]`; postfix propagation `x?`; string slice patterns `str[...]`; named records `User.{ id: 1 }`; result types `!<T, E>`.
  - Raw string/byte prefixes `#"`, `bytes"`, `bytes#"`.
  - Effect/state annotations `@io`, `@Clock`, `@..`, `@&`, `@no(`, `@with(`, `&..`, `&up`, `&up(`, `&no(up)`, `&detach`, `&detach(` (`@&` only when `&` is not followed by `..` or a state keyword).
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
type sum Res { Ok(int); Ready }
let a = Res::Ok(42)                    -- OK
let b = Res::Ready                     -- OK
-- let bad_tok = @                     -- Error [E0120]: unexpected token
-- let bad_eof = 1 +                   -- Error [E0121]: unexpected EOF
-- let bad_open = (1 + 2               -- Error [E0122]: unclosed '('
-- let bad_mismatch = [1, 2)           -- Error [E0123]: mismatched delimiter ')'
-- fn bad_sep(x int) -> int { x }      -- Error [E0124]: missing ':'
```

### Identifiers and Casing Invariants

Ril assigns distinct syntactic roles by ASCII casing (`E0101` wrong role, `E0102` invalid derived module name):

```ril
type HttpServer = .{ port: int }       -- OK: title-cased acronym PascalCase
let local_port = 8080                  -- OK: snake_case local binding
meta let MAX_RETRY = 3                 -- OK: SCREAMING_SNAKE_CASE constant
```

```ril
-- Rejected casing and resolution cases:
-- meta let max_retry = 3              -- Error [E0101]: 'meta let' requires SCREAMING_SNAKE_CASE
-- type user_doc = .{ id: int }        -- Error [E0101]: type identifier must be PascalCase
-- let Some(USER_ID) = Some(1)         -- Error [E0103]: uppercase identifier in pattern binding position
-- meta let MAX_RETRY = 4              -- Error [E0203]: duplicate declaration in same scope
-- let ghost = missing_name            -- Error [E0204]: unresolved identifier
-- type sum A { Dup }; type sum B { Dup }; let _ = (A::Dup, B::Dup) -- OK: variants live in their sum's namespace
-- let _ = Dup                         -- Error [E0204]: unqualified variant requires explicit 'use A::Dup'
-- let _ = 1; let bad_wild = _         -- Error [E0322]: '_' cannot be read as an expression
```

| Casing | Syntax & roles |
| :--- | :--- |
| `PascalCase` | Single `[A-Z]` (`T`, `M`), `[A-Z]` followed only by digits (`T1`, `V2`), or `[A-Z]` with at least one lowercase letter (`UserId`, `HttpServer`, `Sha256`, `V2Beta`). Used for types, variants, nominal constructors, `eff`, `sub`/modules, and type/mode/tail generic parameters |
| `ValueName` (`SnakeCase` / `UnderscoreName`) | Lowercase `_`-separated (`local_port`, `_unused`). Used for locals, parameters, `fn`, `meta fn`, fields, effect ops, static value parameters, and file path segments |
| `ScreamingSnakeCase` | Uppercase starting with `[A-Z]` and containing `_` or $\ge 2$ uppercase letters (`PI`, `UTF8`, `N_MAX`, `V1_0`). Reserved exclusively for `meta let` constants (`E0101` on `let`/other declarations; `E0103` in patterns) |
| `Wildcard` (`_`) | Discard binding/pattern only (`E0322` if read as an expression) |

- **Name resolution (`E0203`, `E0204`)**:
  - Duplicate declarations in the same scope fail `E0203`; unresolved names fail `E0204`.
  - **Shadowing (`E0203`)**: Only inner-block local bindings (`let`/`var`, pattern binders, `recur` state binders, closure parameters) may shadow outer local variables or function parameters. All other shadowing—top-level declarations or `use` imports shadowing Prelude bindings, `where` declarations or block-local `use` shadowing outer/module/Prelude names, and locals shadowing module declarations, imports, or Prelude bindings—fails `E0203`. `Super` cannot be redeclared or shadowed.
  - **Variant scoping**: Sum variants live only in their defining sum's namespace (`Sum::Variant`) unless imported via `use` (at module or block scope); colliding imports fail `E0203`.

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
as       defer    derive   eff      else     ffi      fn       if
in       let      match    meta     mut      new      pkg      pub
recur    ref      return   sub      type     use      var      via
where    with
```

- **Boolean Literal Tokens (`true`, `false`)**: Lexed as boolean literal tokens (`Kind::Bool`) rather than keywords; they remain reserved from identifier and field-label positions (`E0113`) and are valid as boolean literal singleton types (`true`, `false`).
- **Protected Names (`bool`, `int`, `f32`, `f64`, `str`, `bytes`, `never`, `Super`)**: Primitive type names cannot be used as identifiers or field labels (`E0113`), `Super` cannot be redeclared or shadowed (`E0203`), and bare type names in runtime value expressions fail `E0319` (write `<int>`, `<never>`).
- **Contextual Identifiers (`ctl`, `linear`, `nom`, `sum`, `std`, `io`, `up`, `detach`)**: Ordinary `SnakeCase` identifiers in bindings, parameters, paths, and fields (`let ctl = 1`, `let linear = true`, `let nom = 1`, `let sum = 0`, `let io = 1`, `let detach = 1`, `use std/io`). Recognized contextually only in `@ctl`, `linear type`, `linear fn`, `type[(sub|pkg)] nom`, `type[(sub|pkg)] sum`, `use std/...`, `@io`, `&up` / `&up(...)` / `&no(up)`, and `&detach` / `&detach(...)`.

```ril
let ctl = 1                            -- OK: contextual outside '@ctl'
let linear = true                      -- OK: contextual outside 'linear type'/'linear fn'
let sum = 0                            -- OK: contextual outside 'type sum'
let io = 1                             -- OK: contextual outside '@io'
-- let defer = 1                       -- Error [E0113]: reserved keyword
-- let where = 1                       -- Error [E0113]: reserved keyword
-- let pkg = "core"                    -- Error [E0113]: reserved keyword
-- let via = 1                         -- Error [E0113]: reserved keyword
-- type BadField = .{ fn: bool }       -- Error [E0113]: reserved keyword as field label
-- let int = 0                         -- Error [E0113]: primitive type name
```

### Numeric Literals

Ril has three numeric types: arbitrary-precision signed `int`, IEEE-754 binary32 `f32`, and IEEE-754 binary64 `f64`, with no width suffixes. Float literals default to `f64` and infer `f32` contextually from expected types, unary `-`, binary arithmetic/comparison peers, and range patterns.

```ril
let big   = 1_000_000_000_000_000_000_000_000_000_000
let mask  = 0xFF_00
let ratio = 3.14159e-2

-- Rejected:
-- let bad_hex = 0x                    -- Error [E0111]: incomplete hex literal
-- let bad_suf = 42u8                  -- Error [E0111]: numeric suffixes are not supported
-- let bad_inf = 1.0e999               -- Error [E0326]: f64 literal overflows finite binary64
```

- Malformed digits, trailing `_`, or invalid suffixes fail `E0111`; floating-point overflow beyond finite binary32 (`f32`) or binary64 (`f64`) fails `E0326`.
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
let _: bool = url == "https://ril.dev:443/v1" && len(magic) == 8 && len(http_line) == 14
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

- **Interpolation (`E0112`, `E0301`)**: `"{expr}"` inside `"..."` accepts `str`, `int`, `f32`, `f64`, or `bool` (`E0301` otherwise; `E0112` on empty `{}` or malformed braces; `{{` and `}}` escape literal braces).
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

Type expressions follow a strict six-level precedence hierarchy from lowest to highest: refinement (`|>`), union (`|`), prefix (`?`, array `[...]`), range (`..`, `..=`), postfix projection (`.`, `._`), and atomic types (`PrimitiveType`, paths, value literals, records, maps, callables, parenthesized types or static expressions, and unquotes).

```ebnf
PrimitiveType         ::= "bool" | "int" | "f32" | "f64" | "str" | "bytes" | "never"
TypeExpression        ::= TypeRefinement
TypeRefinement        ::= TypeUnion { "|>" RefinementPred }
RefinementPred        ::= QualifiedName [ GenericArgs ]
                        | "\" ValueName "->" TypeStaticExpr
                        | "(" "\" ValueName "->" TypeStaticExpr ")"
                        | "in" "(" ( TypeRange | TypeStaticExpr ) ")"
                        | TypeStaticExpr
                        | TypeRange
TypeUnion             ::= TypePrefix { "|" TypePrefix }
TypePrefix            ::= "?" TypePrefix
                        | ArrayTypePrefix TypePrefix
                        | TypeRange
TypeRange             ::= TypePostfix [ ".." [ RangeBound ] | "..=" RangeBound ]
                        | ( ".." | "..=" ) RangeBound
RangeBound            ::= TypePostfix
TypePostfix           ::= TypeAtom { "." ( FieldLabel | PascalCase | TupleIndex | "[" Expression "]" | Wildcard ) }
TypeAtom              ::= PrimitiveType
                        | TypeReference
                        | ValueLiteralType
                        | ResultType
                        | TypeValueType
                        | MapType
                        | RecordType
                        | MappedRecordType
                        | SumLiteralType
                        | CallableType
                        | TypeFnType
                        | ParenTypeOrStaticExpr
ValueLiteralType      ::= [ "-" ] IntLiteral
                        | CharLiteral | StringLiteral | RawStringLiteral | ByteStringLiteral
                        | "true" | "false"
ParenTypeOrStaticExpr ::= TupleType
                        | MappedTupleType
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
StaticPostfix         ::= StaticPrimary { "(" [ ArgumentList ] ")" | "[" Expression "]" | "." ( FieldLabel | TupleIndex | Wildcard ) }
StaticPrimary         ::= Literal | QualifiedName [ GenericArgs ] | "(" TypeStaticExpr ")"
ResultType            ::= "!<" TypeExpression "," TypeExpression [ "," ] ">"
TypeFnType            ::= "type" "fn" "(" [ TypeExpression { "," TypeExpression } [ "," ] ] ")" "->" TypeExpression
TypeReference         ::= QualifiedName [ GenericArgs ]
```

### Value Types

`bool`, `int`, `f32`, `f64`, `str`, `bytes`, `()`, `never`, unit nominal types (`type nom Marker`), pure-tag sum types where every variant has no payload (e.g., `type sum Color { Red; Green; Blue }`), and nominal types wrapping a value type (e.g., `type nom UserId(int)`, `type(sub) nom Report(str)`) copy by value and have no object identity.

```ril
let a = "hello"
let b = a                              -- Value copy
-- let ref bad_ref = a                 -- Error [E0402]: value type 'str' forbids 'ref'
-- fn bad_param(mut n: int) -> () {}   -- Error [E0401]: value type 'int' forbids 'mut' parameter
```

Value types forbid `ref`, `mut`, `^mut`, `new`, `via`, `clone`, and `derive` (`E0402` in bindings/fields/elements/expressions; `E0401`/`E0411` in parameters/call markers; `E0546` on `-> new`; `E0550` on `via`; `E0301` on `clone`; `E0536` on `derive`).

### Shared Object Types

Records (`.{...}`), nonempty tuples `(A, B)`, arrays `[M]T`, maps `[K: M V]`, `Set<T>`, sums with at least one payload-bearing variant, and nominal types wrapping a shared object have automatically reclaimed object identity. Types are further classified by `Meta::Writable` (`Meta::is_writable(<T>)`) vs. `Meta::Composite` (`Meta::is_composite(<T>)`):
- **Non-writable composites** (closed records, tuples, sums, and nominals containing no `var`, `mut`, `^mut`, `ref`, mutable collection, or capturing/open callable anywhere inside) are deeply immutable by default: they return plain `T` (forbidding `-> new T`, `E0546`) and forbid `mut`/`^mut`/`ref`/`new`/`via`, while remaining eligible for `derive` and `clone`.
- **Writable types** (`[]T`, `[K: V]`, `Set<T>`, records with `var`/`mut`/`^mut`/`ref` fields, open records, capturing/open callables, and composites containing them) admit `mut`/`^mut`/`ref`/`new`/`via` and return `-> new T` when freshly constructed. Immutable bindings (`let`) alias deeply immutable snapshots freely; shared write access requires explicit `^mut`.

### Record Types and Open Record Tails

Record types, values, patterns, and mapped types uniformly use `.{...}`. Record fields may carry orthogonal `Slot` (`var`) and `Access` (`mut`, `^mut`, `ref`) modifiers (`var`, `mut`, `^mut`, `ref`, `var mut`, `var ^mut`, `var ref`), inferred `via` modes, or static `Slot`/`Access` expressions (`S A`, `S`, `A`, `E0356`).

```ril
type WithId<R> = .{ id: int, ..R }
type nom ServerCfg(.{ host: str, port |> Between<1, 65535> = 8080, var retries: Nat = 3, slot: 0..16 = 0 })

fn get_id(item: .{ id: int, .. }) -> int { item.id }

let cfg = ServerCfg::(.{ host: "ril.dev" })
let _: bool = get_id(.{ id: 7, active: true }) == 7
let _: bool = cfg.port == 8080 && cfg.retries == 3 && cfg.slot == 0
let _: bool = get_id(cfg._ |> \_ -> .{ id: 1 }) == 1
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
-- eff Random { fn next() -> int }
-- type BadImpure(.{ seed: int = Random::next() })       -- Error [E0409]: field default must be pure
```

- **Closed records**: Exact field set, order irrelevant (`E0210` duplicate, `E0307` missing, `E0302` unexpected, `E0336` unknown field read, `E0324` dynamic `rec[k]`).
- **Open record tails (`..R` / `..`)**: Opens structural records (row polymorphism) in generic constraints, aliases, or direct callable parameters (`E0306` on non-record/nominal—unwrap via `._`; `E0212` on label overlap; `E0357` on mode mismatch). Anonymous `..` is permitted only in generic constraints and direct callable parameters (and transparent aliases expanded there); concrete storage and return types require closed records or explicit generic tail parameters (`E0344`).
- **Root field visibility & defaults (`sub` / `pkg`, `= expr`)**:
  - Field defaults (`= expr`) are allowed only on root fields of nominal `type nom` records (`E0359` on aliases, nested/anonymous/parameter/sum records). Root fields of transparent nominal records also admit `meta[...]` attributes and leading `sub`/`pkg` representation visibility modifiers (`sub` seals the field outside its defining file or `sub` and its descendant `sub`s; `pkg` seals it outside the defining package; omitted is transparent; placing `pub`, misordering `sub`/`pkg` after `var`/access mode, or placing `sub`/`pkg` on non-root or sealed-payload record fields fails `E0120`).
  - Defaults are allowed only on plain or `var` fields—forbids `mut`/`^mut`/`ref`/`via` and parametric `StorageModeExpression` (`E0404`), self/forward references (`E0408`), and impure expressions (`E0409`).
  - At construction (`ServerCfg::(.{ host: "ril.dev" })`), explicit fields evaluate left-to-right first, then omitted defaults in declaration order.

- **Field refinements (`|>`)**: Record fields may omit `: BaseType` when a leading `|> Pred` uniquely determines the concrete base type (`.{ port |> Between<1, 65535> = 8080 }`); pure ranges and pure range aliases use `:` directly (`.{ retries: Nat = 3, slot: 0..16 = 0 }`).

```ebnf
RecordType          ::= ".{" [ RecordFieldList ] "}"
RecordFieldList     ::= RecordTail
                      | RecordField { "," RecordField } [ "," RecordTail ] [ "," ]
RecordField         ::= { MetaAttr } [ RepVisibility ] [ RecordFieldMode ] FieldLabel ( ":" TypeExpression | StaticProof { StaticProof } ) [ "=" Expression ]
RepVisibility       ::= "sub" | "pkg"
RecordFieldMode     ::= MemberMode | "via" | [ StorageModeExpression ] StorageModeExpression | "var" StorageModeExpression | StorageModeExpression ( "mut" | "^mut" | "ref" )
FieldLabel          ::= ValueName
RecordTail          ::= ".." [ PascalCase ]
MemberMode          ::= "var" [ "mut" | "^mut" | "ref" ]
                      | "mut" | "^mut" | "ref"
```

### Array, Map, Set, and Tuple Types

Arrays `[M]T` / `[n]T` / `[M; n]T`, maps `[K: M V]`, and `Set<T>` are shared-object collections with automatically reclaimed identity; tuples `()` and `(A, B, ...)` are fixed-arity aggregates admitting per-slot access modes (`mut`, `^mut`, `ref`, `via`).

```ril
let xs: [3]int = [10, 20, 30]
let mut table: [str: int] = ["ok": 200]
table["not_found"] = 404
let pair: (int, str) = (1, "one")
let _: bool = xs[0] == 10 && table?["ok"] == Some(200) && pair.1 == "one"
-- Rejected:
-- let bad_map_read = table["missing"] -- Error [E0362]: map key not statically proved present; use 'table?["missing"]' or guard 'if in("missing", table)'
-- let bad_idx = pair.2                -- Error [E0312]: tuple index out of bounds
-- type BadKey = [f64: int]            -- Error [E0328]: 'f64' cannot be a map/set key
-- type BadElem = [var][]int           -- Error [E0356]: element mode forbids 'var'
```

- **Element modes (`E0356`)**: Unmarked `[]T` and `[K: V]` hold deeply immutable elements. Element modes admit `mut`, `^mut`, `ref`, `via`, or a static `Access` expression (`var` / `Slot` is forbidden on collection elements).
- **Array lengths (`E0323`, `E0815`)**: Arrays admit first-class length specifications (`[n]T`, `[mut; n]T`, `[1..]T`, `[..=n]T`, `[Nat]T`) requiring non-negative bounds (`E0815` negative constant, `E0323` unproved; `[..hi]T` implies lower bound `0` and `hi >= 0`). Exclusive `mut []T` with proved `Len == n` may pass to `mut [n]T` ([Dependent, Range, Sized-Array, and Literal Types](#dependent-range-sized-array-and-literal-types)).
- **Linear containers (`E0328`, `E0356`, `E0532`, `E0548`, `E0625`)**: Must-consume linear values (`Ctl<...>` and `linear type`s) live strictly in plain mode-free containers (`[]L`, `[K: L]`, `.{ f: L }`, or sums) extracted destructively (`match`, `let`, or popping/removing in `recur`). They forbid `var` (`E0532`), member access modes (`E0356`), non-destructive indexing (`xs[i]`, `m?[k]`, `E0548`), overwriting/clearing (`E0625`), `Set<T>`, and map keys (`E0328`). User-defined linear collections still support linear-safe `in(k, m)` / `Map::keys` and scoped `ref`/`mut` access inside `recur`.
- **Keys, indexing & order (`E0328`, `E0362`)**:
  - Map keys `K` and `Set<T>` elements require structural equality (`E0328`).
  - Direct map reads `m[k]` and compound assignments `m[k] += v` require static key membership (`k |> in(m)`, `if in(k, m)`, `if m?[k] != None`, or `m[k] = v`; `E0362` otherwise). Safe lookup `m?[k] -> ?V` requires no proof; `m[k] = v` inserts or updates.
  - Lengths and indices have type `int`. Iteration and `String::repr` over maps and sets follow deterministic insertion order (updating an existing key preserves position; removing and reinserting appends at the end).
- **Empty container inference (`E0344`, `E0328`)**: Unannotated empty array `[]` and empty map `[:]` literals defer element/key/value inference within their enclosing function or module item (rejecting unresolved types with `E0344` and invalid inferred map keys with `E0328`).
- **Tuples (`E0312`, `E0356`)**: Zero-element `()` or $\ge 2$ elements `(A, B)`. `(T)` is grouping (`(mut T)` fails `E0356`). Tuple slots default to deeply immutable plain values and admit per-slot access modes (`mut`, `^mut`, `ref`, `via`, or static `Access` expressions; `var` is forbidden with `E0356`).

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
                        | "(" TupleSlot "," TupleSlot { "," TupleSlot } [ "," ] ")"
TupleSlot             ::= [ ElementAccessMode ] TypeExpression
```

### Sum Types and Variant Spreading

Each sum variant declares either a unit tag or **one** payload type (multiple items inside `(...)` form a tuple payload; empty `()` is unit payload `()`).

```ril
pub type sum Shape {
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
let _: bool = opt == Some(99)
let _: bool = res == Ok(42)
-- Rejected:
-- let _ = Shape::Origin()             -- Error [E0338]: unit variant takes no payload
-- type BadSingleRes = !<int>          -- Error [E0120]: '!<T, E>' requires both Ok and Err types
```

- **Scoping, construction & sugars**:
  - Sum variants are default-qualified (`Shape::Origin`, `Shape::Circle(5.0)`), residing only in their defining sum's namespace unless imported via `use` (prelude exports `Some`, `None`, `Ok`, and `Err`). `?T` $\equiv$ `Option<T>`; `!<T, E>` $\equiv$ `Result<T, E>`. Pure-tag sums (no payloads on any variant) are value types.
  - Unit variants stand alone (`None`, `Shape::Origin`; `Shape::Origin()` fails `E0338`). Payload variants use tight `(...)` (`Ok(42)`, `Shape::Rect(10.0, 20.0)`; `Some::(42)` fails `E0338`, named labels fail `E0339`, `mut` args fail `E0406`).
  - Single-argument variants whose payload is `()` or a tuple accept both direct shorthand (`Ok()`, `Ok(1, 2)`, `Some(a, b)` in expressions and patterns) and explicit single-value form (`Ok(())`, `Ok((1, 2))`). Bare payload-variant names act as first-class callables `fn(Payload) -> Sum` (`42 |> Ok`, `5.0 |> Shape::Circle`).
- **Payload modes (`E0356`)**: Single-payload constructors (`Some(ref x)`, `Some(^mut x)`) restrict the outer sum's authority to the payload's mode (`E0522`/`E0510` on unshared `mut`/`[mut]Sum`). Multi-arg sum variants (`Entry::Own(str, mut Box)`, `Entry::Shared(str, ^mut Box)`, `Entry::View(str, ref Box)`) admit per-slot access modes (`mut`, `^mut`, `ref`, `via`; `var` is forbidden `E0356`), matching tuples (`E0551` when decomposing a plain/ref slot as `mut`).

```ebnf
SumTypeDecl        ::= { MetaAttr } [ Visibility ] [ "linear" ] "type" [ "(" RepVisibility ")" ] "sum" PascalCase [ GenericParams ] "{" [ VariantDeclList ] "}"
VariantDeclList    ::= VariantDeclItem { Separator VariantDeclItem } [ Separator ]
VariantDeclItem    ::= VariantSpread | VariantDecl
VariantSpread      ::= ".." TypeReference
VariantDecl        ::= { MetaAttr } PascalCase [ "(" [ VariantPayloadType ] ")" ] [ "->" TypeExpression ]
VariantPayloadType ::= VariantSlot { "," VariantSlot } [ "," ]
VariantSlot        ::= [ ElementAccessMode ] TypeExpression
```

#### Type-Indexed Sums (Pure GADT)

A `type sum` variant may optionally annotate its concrete instantiated result type via `-> SumName<Args...>` (omitting `-> ...` defaults to the enclosing sum with its declared generic parameters):

```ril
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

-- Concrete `Expr<int>` prunes unreachable variants (`LitBool` and `Eq`) statically:
pub fn eval_int(e: Expr<int>) -> int {
    match e {
        Expr::LitInt(n) -> n
        Expr::If(c, t, f) -> if eval(c) { eval_int(t) } else { eval_int(f) }
    }
}

let _: bool = eval_int(Expr::If(Expr::Eq(Expr::LitInt(2), Expr::LitInt(2)), Expr::LitInt(9), Expr::LitInt(0))) == 9
```

- **Pure GADT discipline (`E0204`, `E0306`, `E0814`)**:
  - Variant result annotations must instantiate the enclosing sum type (`E0306`) and satisfy all explicit generic bounds on the sum header.
  - Result index arguments cannot contain static refinements (`E0306`), runtime/symbolic expressions (`E0814`), or nested enclosing type parameters (`E0306`); every enclosing type parameter used in a variant's payload must appear directly as a top-level argument in its result (no free or hidden existential type parameters, `E0204`/`E0306`).
  - Variant spreading (`..Other`) is prohibited both inside a GADT sum and from a GADT sum (`E0306`), and `->` result annotations are prohibited in `<sum { ... }>` literals and forbid return access modes (`E0120`).
- **Invariance, bidirectional narrowing & reachability (`E0301`, `E0351`, `E0811`)**:
  - GADT sums are strictly invariant in every type parameter (preventing covariant refinement exploits such as `Expr<Nat>` as `Expr<int>`, `E0301`).
  - Pattern matching a GADT value in `match`, `if let`, `let ... else`, and `Pattern::Or` (via equation intersection across alternatives) narrows outer generic type parameters locally and re-abstracts arm results bidirectionally under a known expected type (`-> T`, `let r: T = ...`); unannotated matches with incompatible arm types fail `E0351`.
  - Concrete GADT instantiations prune statically unreachable variants from exhaustiveness checking, pattern matching (`E0301` on impossible variant patterns), flat `@no(gc)` layout calculation, MIR lowering, and `Meta::sum_cases(<Expr<int>>)` (which defers when type arguments are unresolved).
  - Polymorphic `-> new T` and `-> ref(...) T` returns accept deeply immutable (`!Writable && !Linear`) narrowed arm values; unbounded polymorphic recursion during monomorphization is rejected with `E0811`.

#### Sum Variant Spreading and Subset Conversion

`..SubType` splices another accessible transparent sum's variants into a superset sum, establishing static sum inclusion $Sub \preceq_{\text{sum}} Sup$ when `Sup` is transparent (or inside a `sub`/`pkg`-sealed sum's transparent scope; sealed outside with `E0308` / `E0301`).

```ril
pub type sum DbErr   { Deadlock; ConnLost(str) }
pub type sum AuthErr { MissingToken; Expired }
pub type sum ApiErr  { ..DbErr; ..AuthErr; BadInput(str) }
-- type ConflictErr { ..DbErr; ConnLost(int) } -- Error [E0213]: conflicting payload for 'ConnLost'

fn handle_err(err: ApiErr) -> (int, str) {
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
| Shared writable `^mut` (with mutable payload members) | Requires `^mut` marker (`Sub as ^mut x` / `(^mut e) as Sup`, `E0510`); returning records `-> new(^mut src)` |
| `ref` / `mut` access (with live/mutable payload members) | Scoped access bounded by source's valid scope; forbids persistent `let ref` (`E0543`) and root `-> ref(src)` (`E0545`); contained return records `-> new(ref src)` |

### Nominal Types, Type Aliases, and Representation Visibility

Ril unifies all type declarations under `type`: transparent aliases (`type A = ...`), erased type functions (`type fn F<...> -> Ret { ... }`), nominal wrapper/marker types (`type nom A(...)`, `type nom A`), and algebraic sum types (`type sum A { ... }`), with orthogonal outer `sub` / `pkg` representation visibility (`type(sub) nom ...`, `type(pkg) sum ...`) and the contextual `linear` modifier:

```ril
pub type nom Disconnected
pub type nom Connected
pub type nom UserId(int)
pub type nom OrgId(int)
pub type nom Point(int, int)
pub type nom Port(1..=65535)
pub linear type(sub) nom Conn<State>(.{ fd: int })
pub type nom BoundedCursor(.{ data: bytes, sub var pos: int = 0 }) |> 0 <= pos && pos <= Len<data>

pub fn open_raw() -> Conn<Disconnected> { Conn::(.{ fd: -1 }) }
pub fn dial(c: Conn<Disconnected>, fd: int) -> Conn<Connected> {
    let Conn::(.{ fd: prev }) = c
    Conn::(.{ fd: prev + fd + 1 })
}
pub fn close_conn(c: Conn<Connected>) -> () { let Conn::(_) = c }
pub fn port_div(n: int, p: Port) -> int { n / p._ } -- Proved non-zero by 'Port' invariant
pub mut fn step_cursor(mut c: BoundedCursor) -> () {
    if c.pos < len(c.data) { c.pos += 1 }
}

let uid = UserId::(42)
let pt = Point::(3, 4)
let port = Port::(8080)
let _: bool = uid._ == 42 && pt._ == (3, 4) && Disconnected._ == () && port_div(16160, port) == 2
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
-- type BadInv(.{ var n: int }) |> n > 0 -- Error [E0356]: mutable invariant fields must be 'sub'-sealed
-- let _ = Port::(0)                   -- Error [E0323]: fails 'Port' static invariant '1..=65535'
-- let _ = Conn.{ fd: 1 }              -- Error [E0338]: nominal record uses 'Conn::(.{ ... })', not 'Conn.{ ... }'
-- type Cyc = Cyc                      -- Error [E0313]: cyclic transparent type alias
-- type BadWrap(BadWrap)               -- Error [E0313]: cyclic nominal wrapper
-- let bad_peek = c1.fd                -- Error [E0308]: 'sub'-sealed representation inaccessible outside defining scope
```

| Form | Example | Identity & runtime representation |
| :--- | :--- | :--- |
| Type alias | `type Point = .{ x: f64, y: f64 }`<br>`type Method = "GET" \| "POST"` | Transparently equivalent to target; zero overhead |
| Closed type set | `type Orderable = int \| f32 \| f64 \| str \| bytes` | Compile-time generic domain only (`E0318` in runtime storage) |
| Nominal type | `type nom Marker`<br>`type nom UserId(int)`<br>`type(sub) nom Token(str)` | Compile-time erased distinct type (`<A> != <B>`, `E0305`); wraps via `::(...)`, unwraps via `._`; deeply immutable by default when non-writable (`!Writable`) |
| Linear type | `linear type(sub) nom File(.{ fd: int, var pos: int })` | Must-consume nominal or sum (`E0625` / `E0549`); supports scoped `ref`/`mut` access unless marked `meta[Meta::ConsumeOnly]` |
| Sum type | `type(sub) sum Secret { A; B(int) }` | Closed tagged union; optional outer `sub`/`pkg` seals representation (`E0308`) |

- **Type aliases & closed type sets (`E0313`, `E0318`, `E0359`, `E0708`)**:
  - `type A = B` expands transparently (`E0313` on cycles; forbids `meta[...]` `E0708` and field defaults `E0359`). Record aliases construct via `Point.{ x: 1.0, y: 2.0 }` and destructure via `.{ x, y }`.
  - Homogeneous literal unions (`"GET" | "POST"`, `200 | 404`) and range/refinement aliases (`Nat = 0..`) are first-class runtime types. Heterogeneous closed type sets (`int | f64 | str | bytes`) are valid only in generic bounds, value parameter types of erased `type fn` functions (`type fn MyNonNaN<x: Float> -> bool { x == x }`), quoted `<A | B>` type values, top-level aliases, and `meta match` patterns (`E0318` elsewhere).
- **Nominal construction & unwrapping (`::(...)`, `._`)**:
  - Distinct compile-time erased identity (`E0305`, `E0313` direct cycles); inherits value vs. `Writable`/`Composite` and must-consume status across interfaces.
  - Unit nominals stand alone (`Marker::()` fails `E0338`). Payload nominals wrap and destructure via tight `::(...)` (`UserId::(42)`, `Req::(.{ k: "a" })`, `let UserId::(n) = u`; bare payload nominal in value position fails `E0319`).
  - Postfix `._` is the mode- and provenance-preserving inverse on values/places (`w._`, `Marker._`, `d._.0 = 9`, `mut bag._`), optional chains (`opt?._`, `opt?._.field`), projection accessors (`\._`, `\?._`, `\.a._`), and types (`UserId._`) (`E0308` sealed, `E0301` non-nominal, `E0715` `?._` on non-option, `E0510` second unshared `let mut` alias).
- **Unified outer `sub` / `pkg` representation visibility (`E0308`, `E0910`)**:
  - Applies uniformly outside the representation body on nominal payloads `type(sub) nom A(B)` / `type(pkg) nom A(B)`, nominal root record fields `.{ sub var pos: int }`, sums `type(sub) sum S { ... }`, and effects `eff(sub) E { ... }`: `sub` seals outside its defining file or `sub` and its descendant `sub`s, `pkg` seals outside the defining package (`E0910` requires `pkg`-accessible representation), and omitted is transparent.
  - **Per-field visibility**: `x.f`, `T.f`, and partial `Name::(.{ f, .. })` require visibility of only the wrapper payload and the accessed field `f` (`sub`-sealed fields stay hidden while transparent fields remain accessible).
  - **Full representation visibility**: `Name::(...)`, `x._`, `T._`, `derive`, `Meta::fields`, `<Name::(let Inner)>`, and `==`/`!=` on sealed records require full accessibility of the payload and every root field (`E0308`).
  - Bodyless `sub` nominal declarations are restricted to compiled `.rili` interfaces and rejected in source files (`E0120`).
- **Nominal static invariants & Pack/Unpack (`E0323`, `E0356`, `E0536`, `E0552`)**:
  - Refinement payloads (`type nom Port(1..=65535)`) and trailing `|> Pred` invariants on non-linear payload nominals verify at every `Name::(...)` (`E0323`), auto-seed into the solver on use, support `derive` blocks with exit re-verification (`E0323`; mid-block draft coercion fails `E0536`, while early `return` / `?` aborts the draft), and remain bidirectional across `.rili` when transparent (`E0552`).
  - Mutable invariants are permitted iff the payload is `Writable` with no `ref`/`^mut` members recursively at any depth, and either the whole payload or every `var`/live/`Writable` root record field is `sub`-sealed (`E0356` otherwise; outer `^mut` sharing is forbidden).
  - Mutating a field unpacks the binding locally and requires re-establishing the invariant (`E0323`) before passing the whole object to any call, before any non-leaf potentially re-entrant/unwinding call, before `defer` / branch joins / `recur(...)` jumps, or at function exit.
- **Deeply immutable records and nominals (`!Writable`)**:
  - Records, tuples, sums, and nominals whose payload contains no `var`/`mut`/`^mut`/`ref` fields, mutable collections, or capturing/open callables are deeply immutable by default (`!Meta::Writable`): construction yields an immutable value without `new`, named functions return `-> T` (never `-> new T`, `E0546`), and bindings/parameters/members forbid `mut`, `^mut`, `ref`, `new`, and `via` (`E0401`/`E0402`/`E0411`/`E0550`), while still supporting functional updates via `derive` and copy via `clone` (`Meta::Composite`).
- **Must-consume `linear` types (`E0625`, `E0549`)**:
  - Contextual `linear` (`[Visibility] ["linear"] "type" ["(" RepVisibility ")"] ("nom" | "sum")`) marks nominal and sum declarations must-consume; wrapping a must-consume payload behind `sub`/`pkg` requires `linear type nom` / `linear type sum` (`E0625`). Phantom type parameters on sums (`type sum Marker<T> { Unit }`) do not confer linearity.
  - Admits pinned `let`/`let mut`, call-scoped `ref`/`mut` parameters (including value-backed `linear type(sub) nom Fd(int)`), 1:1 `recur` threading, and plain root consumption; annotating a `linear` type with `meta[Meta::ConsumeOnly]` (such as `Ctl<F>`) forbids scoped `ref`/`mut` access and `let mut` bindings (`E0401`/`E0402`). Direct linear returns omit `-> new` (`-> File`), while `Writable` wrappers keep `-> new` (`-> new []File`).
  - Forbids `var` (`E0532`), `^mut` (`E0401`/`E0510`), `let ref` (`E0402`), `new` (`E0411`/`E0546`), `via` (`E0550`), member modes (`E0356`), `clone` (`E0301`), `derive` (`E0536`), `==`/`!=` (`E0327`), map/set keys (`E0328`), closure/`&up` capture (`E0625`), and `meta` export (`E0816`).

```ebnf
TypeDecl           ::= [ Visibility ] "type" PascalCase [ GenericParams ] "=" [ "|" ] ( TypeSetKind | TypeExpression )
TypeFnDecl         ::= { MetaAttr } [ Visibility ] "type" "fn" PascalCase "<" TypeFnParam { "," TypeFnParam } [ "," ] ">" "->" TypeFnReturn [ Block ]
TypeFnReturn       ::= [ "linear" ] "type" [ "(" RepVisibility ")" ] ( "nom" | "sum" )
                     | TypeExpression
NominalTypeDecl    ::= { MetaAttr } [ Visibility ] [ "linear" ] "type" [ "(" RepVisibility ")" ] "nom" PascalCase [ GenericParams ] [ "(" NominalPayloadType ")" { StaticProof } ]
NominalPayloadType ::= TypeExpression { "," TypeExpression } [ "," ]
LocalTypeDecl      ::= TypeDecl | TypeFnDecl | NominalTypeDecl | SumTypeDecl
```

### Dependent, Range, Sized-Array, and Literal Types

All first-class refinement, range, sized-array, literal-union, and value-singleton types normalize to an erased refinement `Ref(Base, v. pred(v))` with zero runtime layout overhead:

```ril
pub type Method = "GET" | "POST" | "PUT" | "DELETE"
pub type fn ValidSlice<n: Nat, lo: int, hi: int> -> bool { 0 <= lo && lo <= hi && hi <= n }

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
    let port: 1..=65535 = parse_port(raw)
    let hit = if in(key, m) { m[key] } else { 0 }
    dot([1, 2, 3], [4, 5, 6]) + port + hit
}
let _: bool = demo_dependent(443, ["k": 10], "k") == 485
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

1. **Inline Refinement Types, Refinement Lambdas & Type-Level Pipelines (`A |> P`, `A |> F`, `A |> expr`, `A |> \x -> expr`)**:
   - `|>` threads a type left-to-right just like value pipelines. When the RHS is a type-returning `type` function `F`, `A |> F` applies `F<A>` (and `A |> F<Args...>` applies `F<A, Args...>`, chaining as `T |> WrapA |> WrapB`).
   - When the RHS is a `bool`-returning `type` function `P`, static boolean expression `expr`, or refinement lambda `\x -> expr` binding the subject value `x`, it refines `A` (also valid on static kinds `Type |> Meta::Record`). Inside `<...>` generic argument lists or `<type>` quotes, top-level `>`, `>=`, and `>>` operators in a bare `RefinementPred` require enclosing `(...)` (e.g. `Foo<int |> (x > 0)>`, `Foo<int |> (\x -> x >= 0)>`). Applying a type transformer after a value refinement requires grouping parentheses (`(int |> NonZero) |> Wrap`).
2. **Range Types (`a..b`, `a..=b`, `a..`, `..b`, `..=b`)**:
   - First-class integer and finite `f64` interval types (`0..n`, `0.0..=1.0`; `std/core` exports `Nat = 0..` and `Positive = 1..`; `f64` ranges imply `Finite`). Bare `..` fails `E0120`; `..` does not scan across a newline for an upper bound; `..=` requires an upper bound; `meta let` constants are valid bounds.
   - Symbolic empty ranges (e.g. `lo..hi` when `lo == hi`) are well-formed and stay subtypes only of their base type (`5..2 <: int`). Functions with globally unsatisfiable entry assumptions fail `E0311`; containers over empty element types (`[](5..2)`, `?(5..2)`) remain satisfiable (implying `Len == 0` / `None`).
3. **Sized and Range-Length Array Types (`[n]T`, `[mut; n]T`, `[1..]T`, `[..=n]T`, `[Nat]T`)**:
   - `[e]T` requires `e >= 0` (`E0815` negative constant, `E0323` unproved); `[lo..hi]T` requires `lo >= 0`; `[..hi]T` implies lower bound `0` with `hi >= 0`.
   - `[n]T` allows length-preserving writes (`xs[i] = v`, `Array::swap`) and rejects resizing (`Array::push`/`pop`).
   - Exclusive `mut []T` whose length is proved equal to `n` may pass to `mut [n]T` (never `^mut`; preserving `Len` across the call while invalidating element values; reverse `mut [n]T -> mut []T` fails `E0306`), and supports flow-sensitive length updates and exiting-scope `new` promotion into `new [n]T`.
4. **Sigma Dependent Records & Container Element Refinements (`All<xs, P>`)**:
   - **Sigma dependent records**: Fields may reference strictly earlier immutable (`!var`, plain) fields in trailing refinements (`type Slice<T> = .{ data: []T, lo |> 0..=Len<data>, hi |> lo..=Len<data> }`). Referenced prior fields forbid `var`/`mut`/`^mut`/`ref` storage (`E0363`) and cannot be mutated in place even through an outer `let mut` (`E0406`). Unreferenced `var` fields re-verify on assignment, rvalue projections strip self-relative refinements, and `derive` blocks re-verify dependent fields on normal exit (`E0323`; mid-block draft coercion fails `E0536`).
   - **Container element refinements (`All<xs, P>`)**: `std/core::All<xs, P>` asserts that every element of `xs` satisfies `P`, preserved across indexing, `push`, `xs[i] = v`, and permutations (`swap`/`reverse`/`sort`/`sort_by`). Non-writable container views (`let`/`ref`) permit covariant element weakening (`[](0..n) <: []int`, `[]U8 <: []int`), while mutable containers (`mut`/`^mut`) enforce recursive element invariance (`E0306`).
5. **Homogeneous Value Literal Types, Literal Unions, and Singletons**:
   - Value literal types (`42`, `-1`, `"GET"`, `bytes"OK"`, `true`) and homogeneous literal unions (`"GET" | "POST"`, `200 | 404`) are restricted to `int`, `bool`, `str`, and `bytes` (`f64` literals and heterogeneous unions fail `E0318`). Homogeneous literal unions are zero-overhead runtime types that participate in `match` exhaustiveness.
   - Synthesis widens literals (`let x = 1` synthesizes `int` while retaining the static equality fact `x == 1`); bidirectional checking narrows directly to expected literal/range/sized types.
   - Any erased `int`/`bool`/`str`/`bytes` expression `e` in type position denotes the singleton type equal to `e`; singleton `bool` return types (`-> in(k, m)`, `-> (1 <= n && n <= 65535)`) automatically narrow the `true` and `false` branches at call sites.
6. **Auto-Implicit `0`-Quantity Index Parameters (`E0344`, `E0817`)**: An undeclared `ValueName` identifier `n` in a function, `eff` op, or `CallableType` signature generalizes implicitly to an erased `0`-quantity `Nat` index when all four conditions hold:
   - it does not shadow any outer visible value (`E0203`; `PascalCase` type parameters never auto-generalize);
   - it stays local to its own signature (inner `CallableType` indices do not hoist outward);
   - it occurs at least twice across parameter types, return type, and signature `where`; and
   - it appears at least once in a determining parameter position (`[n]T`, `[n + c]T`, singleton parameter `x: n`, or an exact top-level equality witness `proj(p) == n + c` / `Len<proj(p)> == n + c` along an immutable stable path inside a refined type such as a symbolic type function `Matrix<m, k>`; inequality-only predicates such as `0 <= x && x < n` fail `E0344`).
   Inside bodies, an erased `0`-quantity index may appear only in erased positions (type annotations, local `where`, static `type`-function arguments; referencing it in a closure type adds no `&up`). Evaluating an erased index in a runtime expression or runtime refinement pattern fails `E0817` (bridge through a runtime `Stable` value such as `let n_rt = len(a)`).
7. **Path Stability (`Stable(p)`, `E0363`), Mutable Invariance (`E0306`), Snapshots, and Closures**:
   - **Path stability (`E0363`)**: Path `p = x.f...` is `Stable(p)` iff its root `x` is a non-reassignable value copy, deeply immutable `let` snapshot, `recur` state binding, constant, or `0`-quantity index (never `var`, `mut`, `^mut`, or `ref`). Every persistent dependent type (local annotations, `var`, record fields, collection elements, nominal invariants, `CallableType`, `Ctl<...>`) requires `Stable` paths (`E0363`).
   - **Mutable invariance (`E0306`)**: All writable/reassignable slots (`mut`/`^mut` bindings and parameters, `var`/`mut`/`^mut` fields, `[mut]T`/`[^mut]T` elements) are strictly invariant in refinements, lengths, and literals (`E0306` on weakening or narrowing across mutable boundaries); only plain `let` and read-only `ref` permit covariant refinement weakening (`[n]T <: []T`).
   - **Return stability & `ref` call snapshots**: `mut`/`^mut` parameters cannot appear bare in return types (`E0363`; express post-state facts with `where ->` and `Pre<...>`). Pure read-only `ref` functions (no `^mut` parameters, no unhandled `@Eff`/open `@..`/`&..`/`@&`) may reference `ref` parameters strictly in covariant data-return positions (never inside `fn(...)`/`Ctl<...>`/mutable containers); at call sites the compiler instantiates a fresh snapshot symbol `s_fresh` tied to the entry length/state, invalidating transient facts on overlapping writes or effects (`E0310`/`E0533`) without corrupting the return type.
   - **Closure entry clearing**: Entering any closure body (`\... -> ...`) drops all static proof facts depending on non-`Stable` paths, retaining only `Stable(p)` facts.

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
1. **Type equivalence** ($S \equiv T$):
   - Transparent aliases (`type A = B`), `?T` $\equiv$ `Option<T>`, and `!<T, E>` $\equiv$ `Result<T, E>` expand directly; cyclic aliases without nominal or sum indirection fail `E0313`.
   - Structural records are equal up to field reordering when labels, types, and `Slot`/`Access` modes match.
   - Nominal and sum types compare by declaration identity and static argument equivalence (IEEE-754 bits for `f64`, so `-0.0 != 0.0` while NaNs agree; structural equivalence for collections/records; type equivalence for `type<A>`). Nominal types—including `sub`/`pkg`-visible wrappers—always keep distinct identity `<A> != <Rep>`.
2. **Bottom type**: `never <: T` for every well-formed `T`. Non-completing branches (`return`, `recur(...)`, `panic`, `?`, `...`) contribute their prior effects and obligations without constraining a branch join (`E0351` on incompatible normal branches).
3. **Refinement, range, sized-array, and literal-union implication**: For plain immutable values and read-only `ref` views, a refined type is a subtype of any weaker refinement over the same base type when statically entailed (covering `0..n <: int`, `[n]T <: []T`, `"GET" <: "GET" | "POST" <: str`, and `A |> P <: A`). Writable slots (`mut`/`^mut`/`var`) are strictly invariant (`E0306`).
4. **Covariant immutable wrappers and generic ADTs**: `?S <: ?T`, `!<S1, E1> <: !<S2, E2>`, immutable `[]S <: []T`, and immutable generic ADTs whose type parameters occur strictly in covariant immutable data positions. Mutable/invariant containers, `var`/`mut`/`^mut` fields, and contravariant callable parameters require $S \equiv T$.
5. **Callable subtyping**: Accepts broader parameter types, returns a narrower result type, matches concrete access modes and return provenance, and stays within bounded effect/state sets.

### Generic Parameters, Defaults, and Static Kinds

Declarations admit abstract type parameters (`T`), compile-time value parameters (`cap: int`), storage/access mode parameters (`S: Meta::Slot`, `A: Meta::Access`), and effect row parameters (`@E`). Type declarations (`type`, `TypeFunctionExpr`) admit trailing generic defaults (`E0316` non-trailing, `E0320` forward reference; prohibited on `fn`/`meta fn`, `E0317`).

```ril
fn add<T: int | f64>(a: T, b: T) -> T { a + b }
fn min_ord<T: Orderable>(a: T, b: T) -> T { if a < b { a } else { b } }
let _: bool = add(2, 3) == 5 && add(1.5, 0.5) == 2.0 && min_ord("b", "a") == "a"
type fn MinCap<n: int, lo: int> -> bool { n >= lo }
type Chunk<T = int, cap |> Positive |> MinCap<1> = 64, A: Meta::Access = mut> = .{ A data: []T }
type DefaultChunk = Chunk<>
type FrozenChunk  = Chunk<int, 1, Meta::Access::Immutable> -- OK: 'Meta::Access::Immutable' (or 'let') selects plain immutable member access
```

```ril
-- Rejected generic declarations and arguments:
type fn WrongCheck<n: int> -> type { <str> }
-- type Checked<n: int |> WrongCheck> = int     -- Error [E0306]: static value check must return 'bool'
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

- **Three static kinds (`E0306`)**: Every static-layer entity has one of three kinds:
  - `Type`: first-class data types (`int`, `0..n`, `[n]T`, `int |> NonZero`, `"GET" | "POST"`).
  - Erased scalar (`int`, `bool`, `str`, `bytes`): pure static values (`n`, `42`, `in(k, m)`, `Len<xs>`), denoting singleton types in type positions.
  - `type` function: unapplied or partially applied type-level functions. Writing an unapplied `type` function where `Type` is expected (e.g. `x: NonZero`) fails `E0306` (write `x: int |> NonZero`, `x |> NonZero`, or `x |> Positive`).
- **Closed type sets (`E0301`, `E0306`, `E0318`)**:
  - Written inline (`T: int | f64`), named via alias (`type Orderable = int | f64 | str | bytes`), or computed by a type function returning `<A | B>` or `<never>`.
  - Generic bodies typecheck once at definition time against every admitted member (`E0301`), each instantiation selects one concrete member (`E0306`; `<never>` admits none), and `meta match <T>` over all members is exhaustive. Transparent unguarded type-pattern decision trees (`\T -> match <T> { <int> | <f64> -> <T>; _ -> <never> }`) supply path-specific positive and negative type facts to constrained generic bodies.
  - Heterogeneous closed type sets are valid only in generic domain bounds, value parameter types of erased `type` functions (`\x: Float -> x == x`, where each such value parameter introduces an independent implicit domain variable so `\a: Orderable, b: Orderable -> a < b` fails `E0301` and cross-parameter typing still binds an explicit shared type parameter `\a: T, b: T, T: Orderable -> a < b`), `<A | B>` type quotes, top-level aliases, and `meta match` patterns; using them in runtime storage, runtime parameter/return, or compound-type positions fails `E0318` (homogeneous literal unions like `"GET" | "POST"` are first-class runtime types).
- **Static type and value checks (`E0301`, `E0306`, `E0323`)**:
  - Type checks (`T |> Check<Args>`) pass `T` first and hold iff `Check<T, Args>` returns `true` or preserves `T` ($T \not\equiv \text{never} \wedge \text{Check}\langle T, \text{Args} \rangle \equiv T$).
  - **Explicit layer-by-layer bounds & subsetting**: Every generic `fn`, `meta fn`, `type nom`, `type sum`, and `type` declaration declares its generic bounds explicitly (there are no signature-implied bounds): instantiating a constrained type or calling a constrained function with a type parameter `T` requires `T`'s declared domain or `|>` guards to satisfy or narrow the target constraint (`E0301` / `E0306`; e.g. `IntTarget ⊆ Target`, `Meta::FlatRecord ⊆ Meta::Flat`, `Mmio::Target ⊆ Meta::Flat`, or chained `T |> A |> B`). Inside `meta if` and compile-time boolean conditions, positive checks (`Meta::is_flat(<T>)`, `Guard<T>`) narrow `T` for the guarded branch.
  - Value checks (`cap: int |> NonZero`, `cap |> Positive |> MinCap<1>`) run after kind checking and substitution, accepting `true`, rejecting `false` (`E0323`), and failing `E0306` on non-`bool` results. `Meta::KeyOf<T>` validates field keys of `T`.
- **Strict parameter kinds & type-directed `<...>` bridge (`E0306`, `E0323`, `E0814`, `E0340`, `E0344`)**:
  - Ordinary values and type values cannot supply type parameters (`E0306`); bare type syntax adapts one-way to a declared `type<T>` static value parameter.
  - Inside `<...>` generic argument lists, ambiguous arguments resolve type-directedly against the callee's parameter kind (type expression vs. value expression, including adapting bare type syntax to `type<T>`).
  - `Meta::Slot` (`Let`, `Var`) and `Meta::Access` (`Immut`, `Ref`, `Mut`, `SharedMut`) generic arguments accept both sum constructors and keyword shorthands (`let`/`var`, `mut`/`^mut`/`ref`).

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

Effects (`@Eff`), state clauses (`&up`, `&no(up)`, `&detach`), and open effect/state markers (`@..`, `&..`, `@&`) belong exclusively on `CallableType` arrows and function declarations:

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
| Bare `@Eff` or open `@..` as a `TypeDecl` target | `E0330` |
| Bare `&up` / `&detach` or open `&..` as a `TypeDecl` target | `E0331` |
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
| `let mut x = e` | Pinned (`E0502`) | Writable; existing root sharing requires acknowledgment | Unbound `new`-qualified / constructor `Writable` object (forbids `Ctl<...>` and value types, `E0402`); contained shared sources remain shared |
| `var mut x = e` | Reassignable | Writable; existing root sharing requires acknowledgment | Unbound `new`-qualified / constructor `Writable` object (forbids `Ctl<...>`, `E0532`; cannot anchor `let ref`, `E0531`; cannot promote to `new` at scope exit, `E0546`) |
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
let fixed_doc  = Doc.{ var title: "v0" }
let mut draft  = Doc.{ var title: "v1" }
let ^mut shared = draft                -- Explicit shared writable binding
let ref reader  = draft                -- Pinned read-only live view

shared.title = "v2"
draft.title  = "v3"
let _: bool = reader.title == "v3"
-- Rejected on pinned bindings:
-- fixed_doc = Doc.{ var title: "v1" }     -- Error [E0501]: plain 'let' slot cannot be reassigned
-- let mut bad_unack = draft           -- Error [E0510]: shared alias requires '^mut' acknowledgment
-- reader.title = "v4"                 -- Error [E0520]: 'ref' grants no write authority
-- draft = Doc.{ var title: "new" }        -- Error [E0502]: 'let mut' binding is pinned
-- let ref bad_temp = Doc.{ var title: "x" } -- Error [E0543]: unanchored temporary cannot bind 'let ref'
```

```ril
-- 2. Reassignable 'var' and 'var ref' slots:
type Doc = .{ var title: str }
let fixed_doc = Doc.{ var title: "v0" }
let mut draft = Doc.{ var title: "v1" }
draft.title = "v2"
var slot = Doc.{ var title: "snap1" }
slot = Doc.{ var title: "snap2" }          -- OK: slot replacement of immutable snapshots
-- let ref bad_obs = slot              -- Error [E0531]: reassignable 'var' cannot anchor 'let ref'

var ref cur_view = fixed_doc
cur_view = ref draft                   -- OK: 'var ref' reassignment takes explicit 'ref'
-- cur_view = fixed_doc                -- Error [E0357]: 'var ref' slot requires 'ref' expression
-- let ref bad_vref = cur_view         -- Error [E0531]: reassignable 'var ref' cannot anchor 'let ref'
```

```ril
-- 3. Collection element modes match strictly:
type Doc = .{ var title: str }
let fixed_doc = Doc.{ var title: "v0" }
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
PipelineStep             ::= "|>" [ ArgumentMode ] ( AnonFnExpr | AccessorExpr | InPipelineStep | DerivePipelineStep | PipelineTarget [ TrailingClosure ] ) [ "?" ]
                           | "as" TypeReference
InPipelineStep           ::= "in" "(" ( RangeExpr | Expression ) ")"
DerivePipelineStep       ::= "derive" "(" ( ValueName | Wildcard ) [ "," ] ")" Block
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
MemberExpr               ::= PostfixExpr ( "." | "?." ) ( FieldLabel | TupleIndex | "[" Expression "]" )
IndexExpr                ::= PostfixExpr [ "?" ] "[" ( Expression | SliceRangeExpr ) "]"
RawExpr                  ::= PostfixExpr ( "." | "?." ) Wildcard
PipelineTarget           ::= AtomExpr
                           | PipelineTarget "(" [ ArgumentList ] ")"
                           | PipelineTarget ( "." | "?." ) ( FieldLabel | TupleIndex | "[" Expression "]" )
                           | PipelineTarget [ "?" ] "[" ( Expression | SliceRangeExpr ) "]"
                           | PipelineTarget ( "." | "?." ) Wildcard
AtomExpr                 ::= Literal
                           | HoleExpr
                           | WrapExpr
                           | InExpr
                           | DeriveExpr
                           | DynamicMemberExpr
                           | QualifiedName [ GenericArgs ]
                           | MappedRecordExpr
                           | RecordExpr
                           | MappedTupleExpr
                           | TupleExpr
                           | ArrayCompExpr
                           | MapCompExpr
                           | ArrayExpr
                           | MapExpr
                           | TypeQuoteExpr
                           | IfExpr | MatchExpr | MetaRecurExpr | RecurLoopExpr | RecurJumpExpr
                           | "(" Expression ")"
InExpr                   ::= "in" "(" Expression "," ( RangeExpr | Expression ) ")"
InGenClause              ::= "in" "(" ( RangeExpr | Expression ) ")" [ "as" [ "ref" | "via" ] Pattern [ ":" TypeExpression | StaticProof { StaticProof } ] ]
DeriveExpr               ::= "derive" ( ValueName | "(" Expression "," ( ValueName | Wildcard ) [ "," ] ")" ) Block
WrapExpr                 ::= TypeReference "::(" [ ArgumentList ] ")"
HoleExpr                 ::= "..."
TypeQuoteExpr            ::= "<" TypeExpression ">"
RecordExpr               ::= [ TypeReference ] ".{" [ RecordSpread | RecordValueField { "," RecordValueField } [ "," RecordSpread ] [ "," ] ] "}"
RecordSpread             ::= ".." Expression
RecordValueField         ::= [ MemberMode ] FieldLabel [ ":" Expression ]
TupleExpr                ::= "(" Expression "," Expression { "," Expression } [ "," ] ")"
ArrayCompExpr            ::= "[" InGenClause "->" Expression "]"
MapCompExpr              ::= "[" InGenClause "->" Expression ":" Expression "]"
ArrayExpr                ::= "[" [ Expression { "," Expression } [ "," ] ] "]"
MapExpr                  ::= "[" ":" "]"
                           | "[" MapEntry { "," MapEntry } [ "," ] "]"
MapEntry                 ::= Expression ":" Expression
```

### Arithmetic, Bitwise, Relational, and Logical Operators

Ril operators are strictly typed with no implicit numeric or string coercions:

```ril
let _: bool = 7 / 3 == 2 && -7 / 3 == -2 && -7 % 3 == -1
let _: bool = (~0 == -1) && ((-8 >> 2) == -2) && ((1 << 100) > 0)
fn safe_div_shift(a: int, d |> NonZero, k: Nat) -> int { (a / d) >> k }
let _: bool = safe_div_shift(40, 5, 1) == 4
```

```ril
-- Rejected operator uses:
-- let bad_str_add = "a" + "b"          -- Error [E0327]: '+' is numeric only; write '"{a}{b}"'
-- let bad_div = 10 / 0                 -- Error [E0361]: zero or unproved divisor
-- fn bad_dyn_div(a: int, b: int) -> int { a / b } -- Error [E0361]: divisor not proved non-zero
-- let bad_shl = 1 << -3                -- Error [E0361]: negative, >65536, or unproved left-shift count
-- let bad_bit = true & false           -- Error [E0327]: bitwise '&' requires 'int'
```

- **Arithmetic (`+`, `-`, `*`, `/`, `%`, unary `-`)**:
  - Defined exclusively on `(int, int) -> int`, `(f32, f32) -> f32`, and `(f64, f64) -> f64` (`E0327` on `str`, `bytes`, or `bool`; strings combine via interpolation `"{a}{b}"`).
  - Integer `/` truncates toward zero and `%` satisfies `(a / b) * b + (a % b) == a`.
  - Integer `/` and `%` require a static proof that the divisor is non-zero (`E0361: DivisionOrShiftDomainError` otherwise), satisfied by non-zero literals/`meta let` constants, refinement/range types (`d |> NonZero`, `d |> Positive`), or `if`/`recur`/`match` narrowing (`d != 0`, `d > 0`, `d < 0`).
  - Numeric conversions (`int` ↔ `f32` ↔ `f64` via `Int::to_float<F: Float>` / `Float::to_int_truncating<F: Float>` / `Float::to_int_exact<F: Float>` / `Float::to_f64` / `Float::to_f32`, IEEE-754 bitcasts `Float::to_bits_u32`/`from_bits_u32`/`to_bits_u64`/`from_bits_u64`), text parsing (`Int::parse`, `Float::parse<F: Float>`), and refined integer/IEEE-754 math helpers are explicit library functions in prelude `Int` (`std/int.ril`), `Float` (`std/float.ril`), and `Math` (`std/math.ril`).
- **Bitwise & Shifts (`~`, `&`, `|`, `^`, `<<`, `>>`)**:
  - Defined exclusively on `int` (`E0327` elsewhere) with infinite-width two's-complement semantics (`~x == -x - 1`, `x >> k` arithmetic floor shift).
  - Right shifts `>>` require a static proof that the shift count is non-negative (`k >= 0`, `E0361` otherwise); left shifts `<<` require a static proof that `0 <= k <= 65536` (`E0361` otherwise), preventing unbounded BigInt allocation aborts while preserving arbitrary-precision shifts such as `1 << 100`. Both are satisfied by in-range literals/`meta let` constants, `k |> 0..=65536` / `k |> Nat`, `len(...)`, `Int::abs(...)`, or narrowing guards.
- **Equality & Ordering (`==`, `!=`, `<`, `<=`, `>`, `>=`)**:
  - `==` / `!=` require same-type operands (`E0301`, `E0305` on distinct nominals) recursively excluding callables and `Ctl<...>` continuations (`E0327`). Structural equality over cyclic shared-object graphs is coinductive and terminates.
  - `f32` and `f64` follow IEEE-754 (`NaN != NaN`, `-0.0 == 0.0`); `?T == None` / `!= None` tests the option tag even when `T` lacks equality.
  - Map keys and `Set` elements additionally forbid `f32`, `f64`, and mutable member modes (`E0328`).
  - Static type-value exception: `type<A>` and `type<B>` may represent different types; `<A> == <B>` holds iff `A` and `B` are type-equivalent (`!=` is its complement), regardless of value equality.
  - `<`, `<=`, `>`, `>=` apply to same-type `int`, `f32`, `f64`, `str` (lexicographic UTF-8 scalar order), and `bytes` (`E0327` elsewhere).
- **Logical (`!`, `&&`, `||`)**: Require `bool` operands (`E0350`); `&&` and `||` short-circuit left-to-right.

### Indexing, Slicing, and Static Field Projection

```ril
let xs = [10, 20, 30, 40]
let part = xs[1..3]
let text = "hello, 世界"
let _: bool = part[0] == 20 && part[1] == 30 && xs?[9] == None && text[0..5] == "hello"
let m = ["port": 8080]
let _: bool = m?["port"] == Some(8080) && m?["host"] == None
if in("port", m) {
    let _: bool = m["port"] == 8080           -- Proved present via 'in(...)'
}

type Cell = .{ var v: int }
let mut cells = [Cell.{ var v: 1 }]
let ref elem = cells[0]
let _: bool = elem.v == 1
cells |> mut Array::push(Cell.{ var v: 2 }) -- OK: 'elem' last use has ended
```

```ril
-- Rejected indexing & live-hold overlaps:
-- let _ = m["missing"]                 -- Error [E0362]: map key not statically proved present; use 'm?["missing"]' or 'in("missing", m)'
-- let _ = "abc"[0]                     -- Error [E0352]: 'str' element access uses 'String::scalar_at'
-- let _ = Some(1).0                    -- Error [E0337]: sum has no '.0' projection
-- let ref elem = cells[0]; cells |> mut Array::push(Cell.{ var v: 2 }); assert(elem.v == 1) -- Error [E0537]
```

- **Arrays `[M]T`, `bytes`, and Proof-by-Narrowing (`E0362`)**:
  - Direct indexing `xs[i]` / `b[i]` and indexed assignment `xs[i] = v` require a static bounds proof (`0 <= i < Len<xs>` via `0..Len<xs>`, `0..n`, or `InBounds<xs>`) and fail `E0362` when unproved; `Array::swap`, `Array::remove`, and `String::scalar_at` enforce `InBounds<xs>` and `Array::insert` enforces `WithinLen<xs>` via standard static proof guards (`E0323` when unproved).
  - Boundary-checked alternatives require no proof: `xs?[i] -> ?T`, `b?[i] -> ?int`, `Array::first`, `Array::last`, and `Array::pop`.
  - Single-element bracket indexing on `str` fails `E0352` (use `String::scalar_at`); dynamic bracket indexing on records fails `E0324`.
- **Slicing (`s[a..b]`, `s[a..=b]`, `s?[a..b]`)**: Direct slicing `s[a..b]` requires static local bounds proof (`0 <= a <= b <= Len<s>`, `E0362` otherwise); safe slicing `s?[a..b]` returns `?T`. The static prover tracks exact slice length conservation (`Len<s[a..b]> == b - a`, `Len<s[a..=b]> == b - a + 1`, `Len<s[..k]> == k`, `Len<s[..k]> + Len<s[k..]> == Len<s>`, including on `Some(part)` unwraps of `s?[a..b]`). Slicing produces a fresh `new`-qualified array on `[M]T` (preserving element modes; binding directly to `let ref` fails `E0543`), a Unicode-scalar sub-string on `str`, and a byte sub-sequence on `bytes`.
- **Maps `[K: M V]`**: Direct map reads `m[k]` and compound assignments `m[k] += v` require a static key-membership proof (`k |> in(m)`, `if in(k, m)`, `if m?[k] != None`, or `m[k] = v`; `E0362` otherwise). Boundary lookup `m?[k] -> ?V` requires no proof; direct slot assignment `m[k] = v` inserts or updates key `k`.
- **Container Element Holds (`E0537`)**: On live `[M]T` and `[K: M V]` containers, `xs[i]`, `xs?[i]`, and `m?[k]` establish scoped element holds bounded by the container; mutating or resizing the container while a `ref`/`mut` hold is active fails `E0537` (and overlapping writes during callback traversal fail `E0523`/`E0524`).
- **Tuple & static field projection (`t.0`, `r.[key]`)**: `t.0` projects tuple elements (`E0312` out of bounds; `E0337` on sums, records, collections, or primitives). `r.[key]` projects an accessible record field or tuple slot using a compile-time `meta` key validated by `Meta::KeyOf<T>`.

### Text and Byte Operations

Strings combine via interpolation `"{left}{right}"` or `String::join`. Prelude modules `String` and `Bytes` provide dual-phase text, diagnostic formatting, and byte operations:

```ril
type Pair = .{ var id: int, label: str }
let mut p = Pair.{ var id: 6, label: "ok" }
p.id = 7
let _: bool = String::repr(ref p) == #".{ id: 7, label: "ok" }"# && String::repr(Some(3)) == "Some(3)"
let _: bool = String::starts_with("src/lexer.ril", "src/") && String::ends_with("src/lexer.ril", ".ril")
let _: bool = Bytes::from_array([65, 66]) == Some(bytes"AB") && Bytes::from_array([256]) == None
let _: bool = String::decode_utf8(String::encode_utf8("Ril")) == Some("Ril")
let _: bool = String::decode_utf8(bytes"\xC0\xAF") == None
```

- **`String::repr<T>(via value: T) -> str`**: Pure dual-phase diagnostic formatter accepting plain values/snapshots or `ref` shared-object views (`E0401` on `ref` value types; `mut`/`^mut`/`new` markers rejected).
  - Formats primitives, escaped `str`/`bytes` literals, tuples, collections (`Set([...])` for `Set<T>`, deterministic insertion order for maps and sets), transparent records/sums, and accessible nominal wrappers transparently as their underlying representation (rendering runtime reference cycles as `"..."`).
  - Formats `sub`/`pkg`-sealed nominal and sum types outside their defining scope or package, callables, and `Ctl<...>` continuations as `"<TypeName>"` (or `"<fn>"` / `"<ctl>"`).
- **UTF-8 scalar & byte semantics**: `str` is always valid UTF-8 indexed/sliced by Unicode scalar position (`len(s)` counts scalars; direct `s[i]` is forbidden `E0352`, use `String::scalar_at` or `s[a..b]`). `bytes` is an immutable byte sequence indexed by byte offset (`len(b)` counts bytes; proved `b[i] -> int` yields `0..=255`, boundary `b?[i] -> ?int`). Explicit UTF-8 encoding/decoding and string/byte utilities live in prelude `String` (`std/string.ril`) and `Bytes` (`std/bytes.ril`).

### Pipeline and Fallible Operators

```ril
type Config = .{ host: ?str }
type Route  = .{ pair: (str, int) }
fn resolve_host(cfg: ?Config) -> str { cfg?.host ?? "localhost" }
fn parse_pos(s: str) -> !<int, str> { if s == "80" { Ok(80) } else { Err("bad") } }
fn check_port(p: int) -> !<int, str> { if p > 0 { Ok(p) } else { Err("zero") } }
fn load_port(raw: str) -> !<int, str> { Ok(raw |> parse_pos? |> check_port?) }

let maybe_r: ?Route = Some(Route.{ pair: ("db", 5432) })
let _: bool = maybe_r?.pair.1 == Some(5432) && [10, 20]?[1] == Some(20)
let mut buf = [1, 2]
buf |> mut Array::push(3)
let _: bool = buf |> ref len == 3 && resolve_host(None) == "localhost"
let _: bool = load_port("80") == Ok(80) && load_port("x") == Err("bad")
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
let _: bool = a == 3 && b == 3
-- 10 = 20                             -- Error [E0503]: invalid assignment target
-- a = b = 3                           -- Error [E0701]: chained assignment is prohibited
```

- **Record literals & shorthands (`[Alias].{ ... }`)**: Must initialize every non-defaulted field (`E0307` missing, `E0302` unexpected, `E0210` duplicate); shorthand `.{ id, name }` expands to `.{ id: id, name: name }` (and preserves field-left modifiers, e.g. `Counter.{ var n }`, `View.{ ref item }`, `Holder.{ ^mut item }`). Both anonymous `.{ ... }` and named/nominal `Alias.{ ... }` / `Nominal::(.{ ... })` (`Nominal.{ ... }` fails `E0338`) must explicitly reproduce every declared field's `MemberMode` (`var`, `mut`, `ref`, `^mut`, `var mut`, `var ref`, `var ^mut`) on the left of the field name (`E0357` if omitted or mismatched; on `via` handler fields such as `with Eff = .{ ^mut op: \-> ... }`, the written field-left modifier determines the field's mode while still matching `var`). Repeating `ref`/`^mut` on the right-hand expression of a `ref`/`^mut` field or binding remains valid in the compiler and is flagged by the `redundant_binding_mode` lint.
- **Trailing record spread (`..expr`)**: Copies all remaining fields not explicitly written before it (explicit fields override `spread`). Copying `mut` shared fields requires a `new`/promoted source (`E0510`), overwriting a `linear` field fails `E0625`, transferring unmentioned `linear` fields consumes the source (`E0549`), and spreading a `derive` draft preserves draft confinement (`E0607`).
- **Range syntax placement (`E0120`)**: `..` / `..=` is valid only in `recur` initializers/jumps, slice indices (`xs[a..b]`), `in(x, a..b)`, type expressions (`0..n`), and match patterns — never as a standalone value expression.
- **Assignment Semantics (`target = expr`, `target += expr`, ...)**: Assignment is a `()`-typed expression and does not chain (`a = b = 1` fails `E0701`). Compound assignments evaluate `target`'s receiver/index expression exactly once.
- **Valid `AssignTarget`**: Must be a `var` variable, a `var` record field on a `mut`/`^mut` path, an element of a `mut`/`^mut` array/map, or a field/tuple slot on a confined `derive` draft path.
  - Fails `E0501` on `let` or plain fields, `E0502` on pinned `let mut`/`let ref`, `E0503` on temporaries or non-draft tuple slots, and `E0362` on unproved map compound assignment `m[k] += v`.

### Block Expressions and Local Declarations

A block evaluates its statements top-to-bottom and yields its trailing expression (or `()` if empty, terminated by `;`, or ending in a declaration/statement such as `let`, `var`, `use`, `with` statement, `defer`, or `let ... else`). Local `fn`, `meta fn`, `type`, and `eff` declarations are hoisted into a trailing `where` clause:

```ril
fn compute_tree() -> int {
    let base = 10
    sum(Tree::Node(Tree::Leaf(1), Tree::Leaf(2))) -- Returning 'Tree::Leaf(1)' from 'compute_tree' would fail E0315
where
    type sum Tree { Leaf(int); Node(Tree, Tree) }
    fn sum(t: Tree) -> int {
        match t {
            Tree::Leaf(v)    -> v + base
            Tree::Node(l, r) -> sum(l) + sum(r)
        }
    }
}
let _: bool = compute_tree() == 23
```

```ril
-- Rejected block declaration and initialization orders:
-- let bad_self = bad_self + 1         -- Error [E0207]: 'bad_self' used before initialization
-- fn seq_fn() -> int { 1 }            -- Error [E0703]: move local 'fn' to trailing 'where' clause
-- let early = sum(Tree::Leaf(1))      -- Error [E0207]: 'sum' captures 'base' before 'base' is initialized
-- where let bad_where_let = 1         -- Error [E0702]: value bindings are prohibited in 'where'
-- where eff EscapingEffect { fn ping() -> () } -- Unhandled EscapingEffect::ping() in block fails E0618
```

- **Hoisted `BlockWhereClause` (`E0702`, `E0703`)**: Local `fn`, `meta fn`, `type`, and `eff` declarations belong in the block's trailing `where` clause (`E0703` if placed in `StatementSequence`); value bindings (`let`, `var`), `sub`, or statements inside `BlockWhereClause` fail `E0702`.
- **Initialization Order (`E0207`)**: All `BlockWhereClause` items form one mutually recursive scope hoisted across the block. Value bindings (`let`, `var`) enter scope strictly after their initializer completes; calling a `where` helper before an outer local it captures is initialized fails `E0207`.
- **Local Type Confinement (`E0315`)**: Local nominal and sum types declared in `SignatureWhereClause` or `BlockWhereClause` cannot escape in the enclosing signature or outer mutable storage (transparent `type` aliases in `SignatureWhereClause` expand cleanly; parameterized nominal and sum types are constructed directly via `type fn ... -> [linear] type[(sub|pkg)] nom | sum`).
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
fn binary_search(xs: [n]int, target: int) -> ?(0..n) {
    recur 0..len(xs) as lo..hi {
        if lo >= hi { return None }
        let mid = lo + (hi - lo) / 2
        match {
            xs[mid] == target -> Some(mid)
            xs[mid] < target  -> recur(lo: mid + 1)
            _                 -> recur(hi: mid)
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

let _: bool = find_odd_sum() == 16 && binary_search([2, 5, 9], 5) == Some(1)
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
  - **Single-cursor & dual-endpoint ranges (`E0323`, `E0707`, `E0120`)**:
    - Single-cursor `a..b as i` (or `a..=b as i`) snapshots entry bounds `(a_0, b_0)` once, checks `i < b_0` (or `i <= b_0`) before each iteration (seeding `a_0 <= i < b_0` inside the body), and requires every jump to satisfy `i <= i'` (`E0323` if moving backward). Without `else`, the loop returns `()` and requires every body path to end in `recur(...)`, `return`, `?`, or `panic` (`E0707` otherwise); with `else { ... }`, the loop joins normal body exits with the `else` block (where loop state bindings remain in scope, `b_0 <= i` holds, and `recur(...)` targets any enclosing outer `recur`). An `else` block without a single-cursor initializer fails `E0120`.
    - Dual-endpoint `a..b as lo..hi` (or `a..=b as lo..=hi`) imposes no entry `a <= b` requirement; it anchors `(a_0, b_0)`, maintains monotonic containment `a_0 <= lo && hi <= b_0`, and checks non-expansion `lo <= lo' && hi' <= hi` on every jump (`E0323`; shrinking to empty `lo' >= hi'` is valid). Inside `lo < hi` (or `lo <= hi`), `a_0 <= lo < hi <= b_0` discharges indexing `xs[lo]`, `xs[hi - 1]`, and `xs[mid]` without extra annotations. When the loop body resizes an outer collection `xs`, `b_0 == Len<xs>` is soundly dropped so stale upper bounds cannot discharge `xs[i]`.
  - **Positional & named partial updates (`E0203`, `E0204`, `E0210`, `E0314`)**: Tight `recur(...)` (no intervening whitespace before `(`) accepts either full positional arguments matching slot arity or named partial updates `recur(slot: expr, ...)` listing only changed slots (including `lo`/`hi` endpoints of a `lo..hi` pattern; omitted slots carry forward unchanged). Mixing positional and named arguments or passing empty `recur()` to a stateful loop fails `E0314`; duplicate labels fail `E0210`; unknown labels fail `E0204`; omitting a state slot shadowed by an inner local binding fails `E0203`.
  - **Strict tail position (`E0707`)**:
    - Tight `recur(...)` has type `never`, matches the innermost enclosing `recur` initializers' types and modes, and must occur in strict tail position (passing through `if`/`match`/blocks, non-`ctl` `with`, statement-level `if cond { recur(...) }`, and diverging `let Pat = expr else { recur(...) }`).
    - Non-tail positions, jumps outside `recur`, or jumps crossing a closure, `defer`, `with ctl`, or targeting an outer `recur` fail `E0707`. Non-`recur(...)` exit branches (plus any `else` block) determine the loop's value type (or `never` if all paths jump/diverge).
  - **Iteration-end `defer`, `linear`, and `Result` (`E0549`, `E0625`, `E0720`)**:
    - Each `recur(...)` jump evaluates next-iteration arguments first, runs armed iteration-local `defer` cleanups LIFO (and pops iteration-local non-`ctl` `with` handlers), then jumps in constant stack space (never incurring `@abort` stack overflow).
    - Must-consume linear values / `Ctl<...>` may be threaded 1:1 as `recur` state parameters; consuming an outer linear value inside `recur` fails `E0549`, draining a linear container until `Len<xs> == 0` on exit satisfies `E0625`, and uninspected `Result`s cannot be discarded across a jump (`E0720`).
  - **Loop invariants, termination gate (`E0709`), & `recur @diverge`**:
    - `recur` admits optional inline named predicates and a braceless `where` clause (`RefinementPred`, `recur(e1, ...)`, and local `type` declarations; `->` exit syntax is forbidden, `E0120`) verified on entry and every `recur(...)` back-edge (`E0323`).
    - Every `recur` loop must be proved terminating by explicit `where recur(...)` or automatic termination checking (bounded/doubling cursors, linear upper/lower bounds, collection draining via `pop`/`pop_entry`/`remove`, and deeply immutable algebraic substructures); otherwise it fails `E0709` unless opted out via tight `recur @diverge` (forbidden inside erased `type` functions `E0810`, and still tracked as `@diverge`). See [Static Refinements, Termination, and Static Proof Guarantees](#static-refinements-termination-and-static-proof-guarantees).
  - **Generator `recur in(source) [as [ref | via] pat] [, state_inits...] [LoopSpec] { ... } [else { ... }]`, `meta recur`, & container comprehensions (`[in(source) [as pat] -> elem]`, `[in(source) [as pat] -> k: v]`)**:
    - Unified data-first `in(source) [as [ref | via] pat [: T | |> Guard]]` iterates over integer ranges (`a..b`, `a..=b`), arrays (`[]T`), `bytes`, maps (`[K: V]` yielding `(k, v)`), and sets (`Set<T>` yielding `k`) in deterministic order (omitting `as pat` ignores each element as `_`, e.g. `recur in(0..n) { ... }` and `[in(0..64) -> 0]`). All generator forms are terminating (no `recur @diverge` needed) and hold an active read-only iteration lock over `source` for the duration of the loop body (`E0537` on concurrent mutation of `source`, `E0548` on containers of must-consume `linear` values; released upon entering any `else` block). `pat` must be irrefutable (`E0345`), forbids `var`/`mut`/`^mut` anywhere inside (`E0120`), supports read-only `ref` and mode-polymorphic `via` (including nested sub-bindings such as `recur in(map) as (k, via v)` and `[in(xs) as via x -> f(x)]`; `via` requires a writable mode-dependent source in a `via` scope, `E0412`/`E0550`) alongside optional `: T` / `|> Guard` (statically verified against element facts, `E0323`), and recursively seeds element refinements and invariants (`a <= i < b`, `U8`, `All<P>`, `KeyIn`) into the solver. A `recur` header may combine `in(...)` with additional loop state slots (`recur in(xs) as x, 0 as acc { ... recur(acc + x) } else { acc }`); `recur(...)` arguments update only the non-generator state slots (`recur()` advances a stateless generator loop to the next element), a stateful `recur in` returning `()` may omit `else { () }` (joining normal `()` body exit with iterator exhaustion), and a stateless `recur in` without `else` auto-steps on fallthrough and returns `()`.
    - Compile-time `meta recur in(source) as pat { ... }` unrolls over a compile-time known collection or range inside runtime blocks (binding `pat` as a compile-time constant per iteration) and inside `match` blocks (`meta recur in(Meta::sum_cases(<T>)) as c { S::[c.tag](payload) -> ... }`, alongside `meta if` arm blocks) to generate statically specialized statements or exhaustive `match` arms.
    - Single-layer container comprehensions uniformly replace a literal's element with `in(source) as [ref | via] pat -> <Elem>`:
      - Array comprehension `[in(source) as [ref | via] pat -> expr]` allocates a fresh `new []U` (preserving exact length proofs `SameLen<source>` / `[n]U` for arrays, `bytes`, and nonnegative integer ranges), checks `expr` under a multi-iteration fixpoint (catching outer linear double-consumption `E0549` and `mut` aliasing `E0510`), and guards must-consume element types against early-exit leaks (`E0625`).
      - Map comprehension `[in(source) as [ref | via] pat -> key: value]` allocates a fresh `new [K: V]` (with `0 <= Len<out> <= Len<source>`, last-write-wins on duplicate keys, `E0328` key eligibility, `E0625` rejecting must-consume keys or values, and `E0720` forbidding uninspected fallible entries).
  - **Standard traversal combinators**: `Array::{each, try_each, each_indexed, map, filter, partition, fold, ...}` (`std/array`), `Map::{entries, map_entries, each, ...}` (`std/map`), and `Set::{filter, map, any, all, each, ...}` (`std/set`) build directly on `recur` and `in(...) as ...`.
- **Control Transfers & Guaranteed Tail Jumps (`E0707`, `E0604`, `E0625`, `E0720`)**:
  - `return [expr]` exits the innermost enclosing `fn` or `\... ->` closure (`return` ≡ `return ()`; escaping a `defer` or nested `ctl`-handling `with` boundary fails `E0707`, while top-level `return`/`?` under a function-level statement `with ctl` completes the innermost enclosing top-level `with ctl` boundary).
  - `return recur target(args...)` performs a **guaranteed constant-stack tail jump** in strict tail position of a named function (`E0707` outside strict tail position, inside closures, inside `defer`, or under active `with` handlers). `target` must be either the enclosing function itself, a sibling function declared in the same `where` block, or a regular module-level function (including `sub` namespaces) in the same module file with a matching return type and mode (non-constructing generic instantiation only; polymorphic recursion fails `E0707`, and `@interrupt` handlers are disallowed).
  - Before jumping, arguments are evaluated left-to-right, frame-local `defer` cleanups unwind LIFO, unconsumed `linear` bindings and uninspected `Result`s are checked (`E0625`/`E0720`), and passing a frame-local `ref`/`mut`/`^mut` view across the jump fails `E0604`. Pure tail-jump recursion cycles compile to constant-stack CFG jumps across all targets and clear call-stack `@abort` (mixed cycles containing any non-tail recursive call retain `@abort`).

```ebnf
IfExpr          ::= [ "meta" ] "if" ConditionChain Block
                    [ "else" Block ]
ConditionChain  ::= ConditionItem { "&&" ConditionItem }
ConditionItem   ::= "let" [ "mut" | "ref" | "^mut" | "via" ] UnmodifiedPattern "=" Expression
                  | Expression
MetaRecurExpr   ::= "meta" "recur" InGenClause Block
RecurLoopExpr   ::= "recur" [ "@diverge" ] [ RecurInitList ] [ LoopSpec ] Block [ "else" Block ]
RecurInitList   ::= RecurInit { "," RecurInit } [ "," ]
RecurInit       ::= InGenClause
                  | [ "mut" | "ref" | "^mut" ] RecurArgExpr "as" RecurPattern
RecurPattern    ::= SinglePattern [ ":" TypeExpression | StaticProof { StaticProof } ]
RecurArgExpr    ::= RangeExpr | Expression
LoopSpec        ::= { QualifiedName [ GenericArgs ] } [ "where" LoopWhereList ]
LoopWhereList   ::= LoopWhereItem { Separator LoopWhereItem } [ Separator ]
LoopWhereItem   ::= RefinementPred | RecurMeasure | LocalTypeDecl
RecurJumpExpr   ::= "recur" "(" [ RecurJumpArg { "," RecurJumpArg } [ "," ] ] ")"
RecurJumpArg    ::= [ ValueName ":" ] [ "mut" | "ref" | "^mut" ] RecurArgExpr
ControlTransfer ::= "return" "recur" QualifiedName "(" [ ArgumentList ] ")"
                  | "return" [ Expression ]
```

### Let-Else Bindings

`let Pat = expr else { ... }` unpacks a partial pattern on the happy path and requires the `else` block to diverge (`never`):

```ril
pub type PortNum = 1..=65535

fn validate(header: ?str, raw_port: int, check: fn(str) -> !<(), str>) -> !<(str, PortNum), str> {
    let Some(str["Bearer ", ..token]) = header else { return Err("missing bearer") }
    if !in(raw_port, 1..=65535) { return Err("invalid port") }
    let Ok() = check(token) else { return Err("invalid token") }
    Ok((token, raw_port))
}
```

```ril
-- Rejected let / let-else patterns:
-- let Some(x) = header             -- Error [E0345]: partial pattern in 'let' without 'else'
-- let Some(y) = header else { () } -- Error [E0321]: 'else' block must diverge ('never')
-- let x |> Positive = raw else { return 0 } -- Error [E0810]: static '|>' refinement cannot be tested in 'let ... else'
```

- **Diverging `else` (`E0321`)**: On pattern mismatch, `else` must diverge (`never` via `return`, `recur(...)`, `panic`, or `?`; normal completion fails `E0321`). `let ... else` allows zero-binding assertions such as `let Ok() = check() else { ... }`. Static `|>` refinements cannot be tested in `let ... else` (`E0810`; use `if in(...)` or a runtime predicate function returning a singleton `bool` refinement).
- **Plain `let` (`E0345`)**: `let Pat = expr` without `else` requires an always-matching pattern (`E0345`).

```ebnf
LetElseStmt ::= "let" [ "mut" | "ref" | "^mut" | "via" ] UnmodifiedPattern "=" Expression "else" Block
```

### Pattern Matching

Patterns mirror construction syntax across records, tuples, sum variants, nominal types (`::(...)`), arrays, `int`/`f64` ranges, `str[...]` slices, and range-bind pairs (`lo..hi`), alongside scrutineeless guard `match { ... }`:

```ril
type nom UserId(int)
type sum Step { Resume(Ctl<fn() -> int>); Empty }

fn classify_packet(raw: str) -> str {
    match raw {
        str["{{", ..body, "}}"] -> "json:{body}" -- Non-overlapping: len(raw) >= 2 ("{" does not match)
        str["GET ", ..path]     -> "get:{path}"
        _                       -> "other"
    }
}

fn check_idx(a: [n]int, raw: int) -> ?(0..n) {
    let n_rt = len(a)                              -- Bridge erased 0-quantity 'n' to Stable runtime value
    if !in(raw, 0..n_rt) { return None }           -- Runtime range check narrows statically
    Some(raw)
}

fn classify_port(raw: int) -> str {
    match raw {
        1..=65535 -> "port:{raw}"                  -- Native range pattern narrows statically
        _         -> "invalid"
    }
}

fn run_step(s: Step) -> int {
    match s {                                    -- Destructive match consumes linear 'Ctl<...>' payload
        Step::Resume(k) -> Ctl::resume(k)
        Step::Empty     -> 0
    }
}

fn test_patterns() -> () {
    let UserId::(uid) = UserId::(42)
    let [head, ..tail] = [10, 20, 30] else { panic("empty") }
    let _: bool = classify_packet(#"{ok}"#) == "json:ok" && classify_packet(#"{"#) == "other"
    let _: bool = check_idx([10, 20], 1) == Some(1) && classify_port(443) == "port:443"
    let _: bool = uid == 42 && head == 10 && tail == [20, 30] && run_step(Step::Empty) == 0
}
test_patterns()
```

```ril
-- Rejected pattern and match forms:
-- match true { true -> 1 }                       -- Error [E0303]: non-exhaustive match (missing 'false')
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
| Construction symmetry (`E0120`, `E0301`, `E0314`, `E0344`, `E0349`) | Records and record aliases unpack via `.{ a, b }`, `.{ a, .. }` (anonymous ignore; forbids discarding `linear` `E0625` or fallible `!<T, E>` `E0720`), or `.{ a, ..rest }` (trailing named rest binding remaining accessible fields as a record; forbids capturing sealed fields `E0308` or extracting `linear` from `ref`/call-scoped `mut` `E0528`); sum variants via `Some(x)` / `Shape::Rect(w, h)`; payload nominal types via `UserId::(id)` / `User::(.{ id })` (`E0314` tuple arity; `E0349` invalid pattern expression or `{expr}` interpolation). Positional patterns in sum constructors (`Expr::Block(..)`, `Expr::DeriveExpr(.., None)`, `Ok(a, ..)`), tuples (`(a, .., z)`, `(..)`), and nominal wraps (`Pair::(a, ..)`, `Box::(..)`) allow at most one anonymous `..` (`E0349`) to ignore zero or more consecutive slots: unit variants forbid `..` (`E0314`), `(..)` requires a tuple (`E0301`), unknown-arity tuple rest fails `E0344`, `..hi` remains a half-open range pattern, and ignored slots still enforce linearity (`E0625`) and mandatory result inspection (`E0720`) |
| Scrutineeless guard `match` (`E0303`) | `match { cond -> e1; let pat = v -> e2; _ -> e3 }` (when `{` immediately follows `match`; parenthesize `match ({ ... }) { ... }` to match a block scrutinee) evaluates arms top-to-bottom. Pure `Stable` (or side-effect-free) condition arms feed static exhaustiveness (`E0303`) |
| Strict static/runtime phase boundary (`E0810`, `E0817`) | Static `|>` refinements and erased `type` functions never execute in runtime branching (`match`, `if let`, `let ... else`, or `in(...)`; `E0810`). Use native `RangePattern` (`lo..hi`, `lo..=hi`), `in(x, lo..hi)`, or explicit runtime predicate functions returning singleton `bool` refinements (`fn is_even(n: int) -> Even<n>`) — all of which feed directly into static narrowing and proof discharge |
| Or-patterns, ranges, range-binds & slices (`E0346`–`E0349`, `E0409`, `E0548`, `E0817`) | `P1 \| P2` alternatives bind identical names, types, and modes (`E0346`); no duplicate binders (`E0347`). Range patterns (`lo..hi`, `lo..=hi`, `lo..`, `..hi`, `..=hi`) match `int` or `f64` against pure, non-consuming bound expressions and feed directly into static narrowing (`E0409`/`E0548`; erased `0`-quantity indices fail `E0817`; statically constant empty `int` ranges fail `E0348`; `f64` `NaN` never matches). Range-bind patterns `lo..hi` / `lo..=hi` are valid only in `recur` headers to destructure range initializers. `[a, ..rest, z]` and `str["pre", ..rest, "suf"]` allow at most one `..` (`E0349`); array `..rest` yields a `new` slice; `str[...]` requires non-empty literal segments with `len(s) >= len(prefix) + len(suffix)` |
| Exhaustiveness (`E0303`) | `match` must cover every value — including homogeneous value literal unions (`"GET" \| "POST"`) and statically proved unreachable residuals (`E0303`; guarded arms do not contribute coverage) |
| Modes & linear decomposition (`E0402`, `E0521`, `E0551`, `E0549`) | Value and linear `Ctl<...>` binders forbid `ref`/`mut`/`^mut` (`E0402`). Requesting `mut`/`^mut` from immutable/`ref` fails `E0521`; mutable decomposition of immutable tuple/fixed sub-slots fails `E0551`. Prefix mode applies to root and unmodified leaves (`E0412` on `via` without enclosing `via`). Matching or binding a linear `Ctl<...>` container destructively consumes the scrutinee (`E0549`) and transfers the inner `Ctl<...>` obligation to the pattern binders |

```ebnf
MatchExpr            ::= [ "meta" ] "match" GuardMatchBlock
                       | [ "meta" ] "match" [ "mut" | "ref" | "^mut" | "via" ] Expression "{" [ MatchArm { Separator MatchArm } [ Separator ] ] "}"
GuardMatchBlock      ::= "{" [ GuardArm { Separator GuardArm } [ Separator ] ] "}"
GuardArm             ::= "_" "->" ( Expression | ControlTransfer )
                       | ConditionChain "->" ( Expression | ControlTransfer )
MatchArm             ::= [ "|" ] Pattern [ "if" Expression ] "->" ( Expression | ControlTransfer )
                       | "meta" "recur" InGenClause "{" [ MatchArm { Separator MatchArm } [ Separator ] ] "}"
                       | "meta" "if" ConditionChain "{" [ MatchArm { Separator MatchArm } [ Separator ] ] "}" [ "else" "{" [ MatchArm { Separator MatchArm } [ Separator ] ] "}" ]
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
PatternList          ::= PatternListItem { "," PatternListItem } [ "," ]
PatternListItem      ::= ".." | Pattern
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

Conditions using `== None`, `!= None`, `!`, `&&`, `||`, `let`-chains (`if let Some(a) = x && a > 0 && let Ok(b) = f(a)`), `in(x, target)` (or `x |> in(target)`), singleton `bool` return predicates (`-> in(k, m)`, `-> (expr)`), and early-exit `if` / `recur` / guard `match` checks narrow `?T` bindings, field paths, closed type-set domains (`meta if in(<T>, <Orderable>)`), and numeric/length/membership facts in-place across subsequent guarded paths:

```ril
type Cell = .{ var val: ?int }

mut fn check_narrowing(mut cell: Cell, hook: fn() &.. -> (), eff_cb: fn() @.. -> (), nested: ??int) -> int {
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
        -- let _ = cell.val + 1                 -- Error [E0533]: open-state '&..' call may alias live 'cell.val'
    }
    if cell.val != None {
        eff_cb()
        -- let _ = cell.val + 1                 -- Error [E0533]: open-effect '@..' call may invoke stateful handler
    }
    let snap = clone(ref cell)
    cell.val = None
    if snap.val != None { ok + snap.val } else { ok } -- OK: immutable 'snap' survives 'hook()' and 'cell' writes
}
```

- **Optional unwrapping**: `x != None` (or `!(x == None)`) narrows `x: ?T` by one optional layer to `T`; `if x == None { return ... }` narrows subsequent sequential flow to `T`.
- **Contradictory test (`E0311`)**: Testing `== None` or `!= None` when disjoint from the active optional state of a single-layer `?T` fails `E0311: ContradictoryNarrowingError` (nested `??T` unwraps one layer at a time).
- **Write invalidation (`E0310`)**: Immutable `let` paths through immutable fields narrow without depth limit. Reassigning `var`, writing an overlapping mutable path, or calling an `@Eff` whose enclosing `with` arm writes that path invalidates the narrowing (`E0310: InvalidatedNarrowingAccessError`).
- **Unknown alias / handler hazard (`E0533`)**: Across an open-state (`&..`, `@&`), open-effect (`@..`), or unhandled `@Eff` / `@ctl` call—or a `^mut` write not proved disjoint from a live path (`ref` does not prove independence; `clone` into `let` does)—reading the prior live narrowing fails `E0533: AliasedNarrowingHazardError`. An uncaptured local `var x: ?T` preserves its narrowing across one-shot `@ctl` suspension, whereas captured `var` and live `mut`/`ref`/`^mut` paths invalidate (`E0310` / `E0533`).
- **Solver fact seeding (`E0361`, `E0362`, `E0323`)**: Control-flow guards (`if`, `let`-chains, `match` / guard-`match` arms with fallthrough negation, `recur` range cursors, singleton `bool` returns, `in(k, c)`, `m?[k] != None`, slice length conservation, and nominal/refinement invariants) seed facts into the static proof environment ([Static Refinements, Termination, and Static Proof Guarantees](#static-refinements-termination-and-static-proof-guarantees)).
- **Collection & mutation transfer**: Built-in collection transfer tracks length increments (append/insert), length & `All` preservation (element write, swap/reverse/sort, `clone`, `._`), length decrements (pop/remove), emptying (clear), and key insertion/removal. All other writes, resizing calls, active `defer` mutations before exit, and open-state/open-effect calls soundly invalidate affected facts while preserving uncaptured confined `let mut` / value `var` locals.
- **Closure entry clearing**: Entering any closure body drops all static proof facts referencing non-`Stable` paths.

---

## Functions, Closures, and Callables

### Named Function Declarations and Contrast Matrix

| Declaration form | Syntax | Phase | Effects & state |
| :--- | :--- | :--- | :--- |
| Ordinary `fn` | `[ref \| mut \| ^mut] fn f(...) [@Eff] [&State] -> T { ... }` | Runtime (dual-phase core ops in static eval) | Exact `ref`/`mut`/`^mut` header prefix, explicit `@Eff`, and minimal `&State` (`E0510`, `E0529`, `E0612`, `E0626`) |
| Scoped handler `with fn` | `with [ref \| mut \| ^mut] fn f(...) [@Eff] [@with(E1, ...)] -> [mode] T { ... }` | Runtime (invoked strictly via `with f(...) [as pat]`) | Installs `@with(...)` handlers and optional scoped capability for the remainder of the caller's block |
| Compile-time `meta fn` | `meta [ref \| mut \| ^mut] fn f(...) -> T { ... }` | Static (entered from runtime via `meta expr`) | Pure only (`E0813`); type-value/callable/resource-free (`E0812`, `E0816`) |
| Type function | `type fn F<...> -> Ret { ... }` | Static (erased, zero runtime cost) | Pure only (`E0335`); returns `type` (alias), `[linear] type[(sub\|pkg)] nom \| sum` (nominal/sum constructor), or erased scalar (`int`, `bool`, `str`, `bytes`) |
| Built-in bodyless `fn` | Bodyless `[ref \| mut \| ^mut] fn` in `std/*` stdlib `.ril` | Per built-in specification | Must match registered primitive identity & signature (`E0902`, `E0909`) |

```ebnf
FnWriteMode          ::= "ref" | "mut" | "^mut"
FunctionDecl         ::= { MetaAttr } [ Visibility ] [ "with" ] [ FnWriteMode ] "fn" ValueName [ GenericParams ]
                         "(" [ ParameterList ] ")" ReturnSpec
                         [ SignatureWhereClause ] [ Block ]
SignatureWhereClause ::= "where" SignatureWhereList
SignatureWhereList   ::= SignatureWhereItem { Separator SignatureWhereItem } [ Separator ]
SignatureWhereItem   ::= LocalTypeDecl | FunctionDecl | MetaFnDecl | WherePredicate
WherePredicate       ::= [ "->" ] RefinementPred | RecurMeasure
RecurMeasure         ::= "recur" "(" TypeStaticExpr { "," TypeStaticExpr } [ "," ] ")"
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
ReturnType           ::= [ ReturnMode ] TypeExpression
ReturnMode           ::= "new" [ "(" ReturnDependencyList ")" ]
                       | "via" [ "(" ReturnSources ")" ]
                       | "mut"
                       | ( "ref" | "^mut" ) [ "(" ReturnSources ")" ]
ReturnSources        ::= ValueName { "|" ValueName }
ReturnDependencyList ::= ReturnDependency { "," ReturnDependency } [ "," ]
ReturnDependency     ::= ( "ref" | "^mut" ) QualifiedName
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

- **`SignatureWhereClause` (`E0704`, `E0702`, `E0120`)**: Braceless `where` list terminated by `{` on bodied functions (`where { ... }` and `pub`/`pkg` fail `E0120`). Admits local declarations (`type`, `fn`, `meta fn`; `eff`/`sub` fail `E0704`; value bindings fail `E0702`), scope-level contract predicates (`RefinementPred` entry preconditions and `-> RefinementPred` exit postconditions, written as `Pred<args>`, static boolean `expr`, or `\v -> expr`), and lexicographic termination measures (`recur(e1, ...)` with tight `(`; forbidden with `->` or on `eff` operations, `E0120`). Bodyless functions and `eff` operations also admit scope-level `where` predicates. Visible across the signature (`PipelineConstraint`, `StaticProof`, types) and body.
- **Signature confinement (`E0706`, `E0315`)**: Types and predicates in the signature must come from `SignatureWhereClause` or an enclosing scope (`E0706` on `BlockWhereClause` references). Non-transparent local nominal and sum declarations in `SignatureWhereClause` cannot escape in the signature (`E0315`).
- **Downward isolation & uniqueness (`E0705`, `E0203`)**: `SignatureWhereClause` cannot reference `BlockWhereClause` (`E0705`); `BlockWhereClause` may reference `SignatureWhereClause`. Duplicate names across both tiers fail `E0203`.
- **Stateful `where` helpers with `Writable` state records**: Block-level `where` helpers read outer immutable `let` bindings directly without `&up` and list only live captured bindings in `&up(...)` (non-transitively: a helper calling another `where` helper declares only its own live captures, or bundles mutable locals into a single `Writable` state record captured via `&up(mut state)`):

```ril
pub fn collect_positive(xs: []int, limit: int) -> new []int {
    let mut state = State.{ mut out: [], var seen: 0 }
    recur 0..len(xs) as i {
        visit(xs[i])
        recur(i + 1)
    }
    state.out
where
    type State = .{ mut out: []int, var seen: int }
    mut fn visit(x: int) &up(mut state) -> () {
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
| `^mut x: T` | `^mut path` or `\|> ^mut` | Shared writable binding; requires reachable retention beyond call scope (`E0527`; `-> new(^mut x)` or `-> ^mut(x)` on return) |
| `new x: T` | `expr` or `\|>` | Receives an unbound `new`-qualified `Writable` object (`E0548` on an already-bound source or when a non-`via` `-> new` callee would erase `expr`'s contained existing sources; `E0411` on value types). Inside the callee, `x` is directly readable and writable (`x.field = ...`) and promotes back to `new` at function exit |
| `via x: T` | Mode-dependent | Instantiates static mode template from caller's supplied mode |

```ril
type Node = .{ var val: int }
mut fn bump_node(mut n: Node) -> () { n.val += 1 }
fn take_node(new n: Node) -> int { n.val }

fn test_params() -> () {
    let mut n0 = Node.{ var val: 5 }
    bump_node(mut n0)
    let mut s0 = Node.{ var val: 1 }
    let ^mut sh = s0
    bump_node(mut sh)                   -- OK: call-scoped 'mut' parameter accepts '^mut' path
    let _: bool = n0.val == 6 && s0.val == 2
    let _: bool = take_node(Node.{ var val: 6 }) == 6 -- OK: unbound 'new' expression satisfies 'new' parameter
}
test_params()
```

```ril
-- Rejected parameter declarations and call sites:
-- bump_node(n0)                        -- Error [E0405]: missing 'mut' marker at call site
-- bump_node(ref n0)                    -- Error [E0406]: argument mode 'ref' does not match 'mut'
-- bump_node(mut Node.{ var val: 1 })       -- Error [E0410]: 'mut' requires an addressable writable path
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
    let _: bool = connect("db.local", tls: false) == "db.local:8080 (tls=false)"
    let _: bool = step_from(5) == 10
}
test_defaults()
```

```ril
-- Rejected defaults and named arguments:
-- connect("db.local", host: "dup")       -- Error [E0325]: parameter 'host' bound twice
-- connect("db.local", prt: 90)           -- Error [E0339]: unknown parameter label 'prt'
-- mut fn bad_mut_def(mut n: Node = Node.{ var val: 0 }) -> () { n.val += 1 } -- Error [E0404]
-- fn bad_fwd_def(a: int = b, b: int = 1) -> int { a + b }                 -- Error [E0408]
-- fn bad_io_def(s: str = { Io::println("x"); "a" }) @Io::Console -> str { s } -- Error [E0409]
```

- **Permitted default modes (`E0404`)**: Plain, `ref`, and `meta` parameters on `FunctionDecl`, `MetaFnDecl`, and `AnonFnExpr` may declare `= default_expr`; defaults on `mut`, `^mut`, `new`, or `via` parameters fail `E0404`.
- **Default scope & purity (`E0408`, `E0409`, `E0910`)**:
  - Defaults may reference earlier plain immutable or `meta` parameters (`ref b: T = a` may also alias an earlier `ref a: T`). Self/forward references fail `E0408`; `@Eff`, reading live `ref` fields, referencing `mut`/`^mut`/`new` parameters, or mutable state fails `E0409`.
  - Exported callables require referenced module bindings to satisfy `E0910`.
- **Evaluation & binding (`E0325`, `E0339`, `E0314`, `E0338`)**: Explicit arguments evaluate left-to-right in written order, then omitted defaults in parameter order.
  - Positional arguments bind the next unbound parameter; `label: expr` binds `label` (`E0339` unknown, `E0325` duplicate, `E0314` missing required, `E0338` non-callable).
- **`CallableType` boundary (`E0314`)**: `CallableType` carries optional parameter labels by position and strips default expressions (`E0314` when omitted through a `CallableType` value).

### Return Construction, Access Modes, and Sources

| Return form | Meaning & static check |
| :--- | :--- |
| `-> T` | Value type, non-writable composite (`!Writable`), `meta fn` snapshot, or existing deeply immutable writable snapshot (`E0544` if all normal return paths of a named `fn` produce a `new`-qualified `Writable` value; `E0528`/`E0535` if live or writable) |
| `-> new T` | `new`-qualified writable root with no independent surviving aliases into `new` subgraphs (`E0546` if `T` is non-writable or non-fresh); target selects modes for `new` subgraphs |
| `-> new(ref y, ^mut z) T` | `new`-qualified writable root recording contained existing live read-only (`ref y`) and shared writable (`^mut z`) object sources; deeply immutable parameters are omitted (`E0529` if written) while still tracked internally in summaries |
| `-> ref(x \| y) T` | Read-only view rooted in formal `x` or `y`'s call-entry graph (`E0545` on local or temporary sum-subset wrapper); when all contributing inputs are deeply immutable snapshots, the result attenuates to deeply immutable (`attenuate(immutable, ref) = immutable`), allowing plain `let` reception without `ref` (e.g. `Array::first`/`Array::last -> ref(xs) ?T`) |
| `-> ^mut(x \| y) T` | Shared writable result rooted in `^mut` formal `x` or `y`'s call-entry graph (`E0545` on call-scoped `mut`) |
| `-> via(x \| y) T` | Mode- and provenance-forwarding return of a named `via`-parameterized function naming its exact contributing `via` source parameter(s) (`E0412` without an enclosing `via` parameter, `E0545` if omitted or invalid, `E0529` if unused); `CallableType` and `with fn` write bare `-> via T` |

**1. Root returns (`ref(...)` and `-> new`)**:

```ril
type Node = .{ var val: int }

ref fn pick_ref(cond: bool, ref a: Node, ref b: Node) -> ref(a | b) Node {
    if cond { a } else { b }
}
fn make_nodes() -> new [2]Node { [Node.{ var val: 1 }, Node.{ var val: 2 }] }
fn make_staged() -> new [2]Node {
    let mut xs: []Node = [Node.{ var val: 1 }]
    Array::push(mut xs, Node.{ var val: 2 })
    xs
}
fn edit_factory(factory: fn() -> new []Node) -> int {
    let mut xs: []Node = factory()            -- OK: 'new' qualification survives callable storage
    Array::push(mut xs, Node.{ var val: 3 })
    len(ref xs)
}

fn test_returns() -> () {
    let snap: []Node = make_nodes()            -- Freezes graph as immutable []Node
    let mut edit: [mut; 2]Node = make_nodes()  -- Receives 'new' graph as [mut; 2]Node
    edit[0].val = 10
    let mut shared: [^mut; 2]Node = make_nodes()
    shared[0].val += 1
    let _: bool = snap[0].val == 1 && edit[0].val == 10 && edit_factory(make_staged) == 3
}
test_returns()
```

**2. Contained existing sources (`-> new(...)`)**:

```ril
type Cell = .{ var value: int }
type Shelf = .{ mut rows: [^mut]Cell }
type fn HasRows<s: Shelf> -> bool { Len<s.rows> > 0 }

^mut fn shared_shelf(^mut cell: Cell) -> new(^mut cell) Shelf |> HasRows {
    Shelf.{ mut rows: [^mut cell] }
}
fn wrap_snapshot(cell: Cell) -> new [1]Cell { [cell] }
ref fn wrap_view(ref cell: Cell) -> new(ref cell) [ref]Cell { [cell] }
fn wrap_option(cell: Cell) -> ?Cell { Some(cell) }
fn id_new(new xs: []Cell) -> new []Cell { xs }

fn test_contained_sources() -> () {
    let mut cell = Cell.{ var value: 0 }
    let mut shelf = shared_shelf(^mut cell)
    shelf.rows[0].value += 2
    let _: bool = cell.value == 2                  -- Independent existing source remains valid and shared
    let snapshot = Cell.{ var value: 5 }
    let wrapped = wrap_snapshot(snapshot)    -- OK: every existing boundary is deeply immutable
    let mut copied: [mut; 1]Cell = clone(wrapped)
    copied[0].value += 1
    let _: bool = snapshot.value == 5 && len(id_new([Cell.{ var value: 9 }])) == 1 && copied[0].value == 6
}
fn read_wrapped(cell: Cell) -> ?int {
    let payload = wrap_option(cell)?         -- Existing immutable payload inside '?Cell'
    Some(payload.value)
}
test_contained_sources()
```

**3. Rejected return and provenance cases**:

```ril
-- Rejected root and contained-source returns:
-- ref fn bad_wrap_ref(ref n: Node) -> new [ref]Node { [n] }          -- Error [E0510]: missing '-> new(ref n)'
-- fn bad_src(mut a: Node) -> ^mut(a) Node { a.val += 1; a }          -- Error [E0545] / [E0528]
-- ref fn bad_new(ref a: Node) -> new Node { a }                      -- Error [E0546]: 'ref' is not 'new'-qualified
-- type WrongShelf = .{ mut rows: [mut]Cell }
-- ^mut fn bad_shelf(^mut c: Cell) -> new(^mut c) WrongShelf { WrongShelf.{ mut rows: [^mut c] } } -- Error [E0357]
-- fn bad_immut_new(cell: Cell) -> new(cell) [1]Cell { [cell] }       -- Error [E0529]: immutable-only source omitted from '-> new(...)'
-- let frozen = shared_shelf(^mut cell)                               -- Error [E0535]: surviving outside writer
-- let mut bad_view: [mut]Cell = wrap_view(ref cell)                  -- Error [E0522]: existing read-only element
-- let _ = id_new(wrap_snapshot(snapshot))                            -- Error [E0548]: non-'via' '-> new' rejects contained sources
-- let mut bad: [mut]Cell = wrap_snapshot(snapshot)                   -- Error [E0522]: existing element cannot gain writes
-- let mut bad_opt = wrap_option(cell)?                               -- Error [E0520]: payload itself is not new
```

- **Contained existing sources (`E0510`, `E0522`, `E0529`, `E0545`)**:
  - Named definitions must declare every contained existing live (`ref y`) and shared writable (`^mut z`) object source inside `-> new(...)` (`E0510` if omitted).
  - Plain deeply immutable `let` parameters are omitted from `-> new(...)` (writing an immutable-only source inside `-> new(...)` fails `E0529`): the compiler still tracks immutable origins internally in function summaries so direct calls forbid retargeting existing elements to writable modes (`E0522`/`E0520`), while indirect `fn(...) -> new R` returns mark an opaque fresh root allowing outer container mutation (`let mut xs: []T = f()`) without escalating inner elements (`let mut xs: [mut]T = f()`, `E0522`). Value copies and plain `-> T` returns need no `-> new(...)`.
- **`new` parameter forwarding (`E0548`)**: A non-`via` `new x: T` parameter cannot supply existing-source boundaries to a `-> new R` result (`E0548` at call sites when `x` carries contained existing sources). Forward arbitrary contained sources with `fn f<T>(via x: T) -> via(x) R`.
- **Deep source tracking (`E0546`, `E0528`)**: Sources are tracked through arbitrary nesting, cycles, and aliases; projection, pattern decomposition, `._`, `?`, and sum re-wrapping preserve the selected subgraph's qualification.
  - An outside path back into a `new` subgraph invalidates `new` qualification (`E0546`); escalating authority on a returned existing source fails `E0528`.

### Callable Types and Signatures

#### Mandatory Signature Inference and Completion

The compiler infers complete effects and provenance for every callable body:
- **Named `fn` definitions**: Spell exact 4-level access-mode prefixes (`^mut fn` when declaring any `^mut` parameter or `&up(^mut ...)` capture; `mut fn` when declaring any `mut` parameter, `&up(mut ...)` / `&up(var ...)` capture, or unconditional write/retain to a root `via` parameter; `ref fn` when declaring any `ref` parameter or `&up(ref ...)` / live read `&up(x)` capture without writes; plain `fn` otherwise — `E0510` if missing, `E0529` if excessive), exact unhandled `@Eff` (`E0612`, unused `@Eff` fails `E0626`), minimal state clauses (`&up(...)`, `&env`, `&no(up)`, `&detach(...)` — `E0510` missing, `E0529` excessive), and exact return modes/provenance (`-> new T`, `-> new(ref y, ^mut z) T`, `-> ref(x) T`, `-> ^mut(x) T`, `-> via(x) T` — `E0544`/`E0528`/`E0545`/`E0546`). Named `fn`s returning a `new` `Writable` value declare `-> new T` (`E0544`).
- **Form separation (`E0538`)**: `&up`, `&up(ref)`, `&up(mut)`, and `&up(^mut)` appear on `CallableType`; concrete `&up(x)` appears only on local named `fn`s (`E0538`). `&env` marks callables that produce or publish an escaping live (`var`/`ref`/`mut`/`^mut`) closure environment (`E0510` if omitted, `E0529` if no live closure environment escapes).
- **Anonymous closures (`\... -> ...`)**: Infer their exact callable signature. Closures cannot capture linear `Ctl<...>` continuations (`E0625`). Written `@Eff` / `&State` / `: type` annotations constrain inference.
- **One-shot `linear fn`**: Prefixing a `CallableType` with contextual `linear` (`linear fn(...) ... -> ...`) marks a callable parameter or value as invoked **at most once** (enforced at call sites and enabling safe consumption of outer linear values inside inline callbacks such as `Sys::Buffer::split_mut` or `Array::split_mut`).

#### Closed, Open, and Polymorphic Effect and State Sets

- **Closed vs. open bounds (`E0547`, `E0616`)**: Omitted sets are closed empty (`@()` denotes the empty effect row in generic arguments). `@..` (any effects, including `@ctl`; combine with `@no(ctl)` for direct-only effects forbidding `@ctl`, `E0616`), `&..` (open state/provenance), and `@&` (open both effects and state; `@&..` fails `E0120`) open compiler-tracked bounds on `CallableType` in parameters, record fields, and collection elements (`E0547` on `EffectOpDecl`, outer arrows of named definitions, or local `where` functions capturing open-effect callables via `&up(...)`). Open `&..`/`@&` (and `&up(mut)`) callback parameters are automatically mode-polymorphic; writing `via` on them fails `E0550`.
- **Call-site propagation & local discharge (`E0534`)**: Named functions taking open-effect callback parameters propagate invoked callback effects automatically at each call site without repeating `@..` on the outer arrow, while effects handled locally inside the body (`fn f(cb: fn() @Clock @.. -> T) -> T`) are discharged from the caller. Such functions require direct application (`E0534` as first-class values; wrap in a closure or use `<@E>` instead).

When multiple callbacks, stored types, first-class higher-order values, or `eff` declarations must share or return the same polymorphic effect row, declare an explicit flat idempotent effect row parameter `<@E>` (and combine with `@no(ctl)` for direct-only rows): `@..` is syntactic sugar for an anonymous `<@E>`. Underlying effects, state obligations, and provenance remain tracked through bindings, records, collections, and module interfaces and are charged at every call site.

Access modes remain orthogonal to `@..`/`&..`/`@&`: immutable fields/bindings forbid `&up` (`E0535`) while admitting any `@Eff`; mutable `&up` closures require `mut`/`^mut`/`M`/`via` storage; linear `Ctl<...>` continuations are mode-free (`E0402`/`E0532`) and live in plain mode-free bindings, records, sums, arrays, and maps (`[]Ctl<...>`, `[K: Ctl<...>]`, `.{ k: Ctl<...> }`).

```ril
type PureFn   = fn(int) -> int             -- Closed empty effects, closed pure state
type IoFn     = fn(str) @io -> ()          -- Closed {io}, closed pure state
type ReadObs  = fn() &up(ref) -> int       -- Pure effects, read-only closure env (invocable via ref)
type MutStep  = fn() &up -> int            -- Pure effects, mutable closure env (requires mut/^mut path)
type ContStep = Ctl<fn(int) -> str>        -- Linear must-consume delimited continuation from 'with @ctl'
type AnyEff   = fn() @.. -> ()             -- Open effect set (may include ctl), closed pure state
type DirectCb = fn() @.. @no(ctl) -> ()    -- Open direct-only effect set (forbids ctl), closed pure state
type AnyState = fn() &.. -> ()             -- Closed empty effects, open state/provenance
type AnyCall  = fn() @& -> ()              -- Open effects and open state/provenance

-- Open '@&' tracks underlying effects, state, and callable mode without repeating '@..' or 'via':
fn call_open(f: fn() @& -> int) -> int { f() }

-- Explicit effect row variable '<@E>' correlates multiple callbacks and returned closures:
fn compose<A, B, C, @E>(f: fn(A) @E -> B, g: fn(B) @E -> C) -> fn(A) @E -> C {
    \x -> g(f(x))
}

fn test_callables() -> () {
    let mut count = [0]
    let ^mut inc = \-> { Array::push(mut count, 1); len(ref count) }
    let _: bool = call_open(^mut inc) == 2
    let h = compose(\x: int -> x + 1, \y: int -> y * 2)
    let _: bool = h(5) == 12
}
test_callables()
```

| Callable annotation | Effects (`@`) | State & provenance (`&`) |
| :--- | :--- | :--- |
| *(omitted)* | Closed empty (`@()`) | Closed pure (reusable via immutable access) |
| `@io` | Closed `{io}` | Closed pure |
| `&up(ref)` | Closed empty | Read-only closure env (invoked via `ref`; pure callables matching `&up(ref)` stay immutable) |
| `&up` | Closed empty | Mutable/abstract closure env (requires `mut`/`^mut` path, `E0520`) |
| `&env` | Closed empty | Produces or publishes an escaping live (`var`/`ref`/`mut`/`^mut`) closure environment (`fn() <: fn() &env`; covered by `&..` and `@&`) |
| `Ctl<fn(...) -> ...>` | Closed empty on `fn` | Mode-free `sub`-sealed linear must-consume one-shot continuation handle from `with @ctl` (`std/ctl`: `meta[ThreadPinned, ConsumeOnly] pub linear type(sub) nom Ctl<F \|> Signature>(F)`, re-exported in prelude with `Ctl::Signature`; admits only mode-free 0- or 1-parameter callables; `E0625` if unconsumed; discharged by `Ctl::resume(k, ...)` or `Ctl::unwind(k)`; direct `k(...)` fails `E0338`; forbids `mut`/`ref`/`^mut`/`new`/`var`, `clone`, `derive`, `==`, and closure capture) |
| `@..` | Open effect set (tracked & charged at call; sugar for anonymous `<@E>`) | Closed pure (live narrowings still reject handler writes, `E0533`) |
| `@.. @no(ctl)` | Open direct-only effect set (forbids `@ctl`, `E0616`) | Closed pure |
| `@E` | Polymorphic flat idempotent effect row parameter (`<@E>`; combine with `@no(ctl)` to forbid `@ctl`) | Closed pure (combinable with `&...`) |
| `&..` | Closed empty | Open state/provenance set (tracked & charged at call; automatically mode-polymorphic on callback params) |
| `@&` | Open effect set (tracked & charged at call) | Open state/provenance set (tracked & charged at call; automatically mode-polymorphic on callback params) |

#### Callable Compatibility

```ril
type Cell = .{ var v: int }
type Obs  = fn() &up(ref) -> int
type Step = fn() &up -> int

ref fn read_obs(ref f: Obs) -> int { f() }     -- OK: '&up(ref)' is read-only
mut fn run_step(mut f: Step) -> int { f() }    -- OK: '&up' invoked through 'mut' path
```

```ril
-- Rejected callable signatures and conversions:
-- ref fn bad_step(ref f: Step) -> int { f() } -- Error [E0520]: '&up' requires 'mut' or '^mut' callable path
-- pub fn len(x: int) -> int                   -- Error [E0909]: built-in signature mismatch in prelude
-- fn bad_open() @.. -> () {}                  -- Error [E0547]: named definitions cannot declare '@..' or '&..' on their outer arrow
-- ref fn bad_ret(ref a: []int) -> []int { a } -- Error [E0544]: missing 'ref(a)' return mode annotation
-- fn bad_new_omit() -> []int { [1, 2] }       -- Error [E0544]: missing 'new' return mode annotation
-- let pure_cb: fn() -> () = \-> Io::println("hi") -- Error [E0534]: '@Io::Console' incompatible with pure 'fn() -> ()'
-- let mode_cb: fn([]int) -> () = \mut xs: []int -> Array::push(mut xs, 1) -- Error [E0407]: mode 'mut' vs plain
-- let idle_cb = \mut _xs: []int -> ()         -- Error [E0527]: wildcard does not waive 'mut' use
```

Under `MatchCallable`, a callable of actual signature $C_{\text{act}}$ matches expected `CallableType` $C_{\text{exp}}$ (`E0534` on signature/return-mode mismatch, `E0407` on parameter mode mismatch, `E0616` on `ctl` effect into `@no(ctl)`) iff:
1. **Types & modes**: Parameter count matches (`E0314`), parameter types are contravariant, return type is covariant, concrete parameter modes match (`E0407`; `mut`/`^mut` definitions still satisfy `E0527`), and return modes/sources satisfy $C_{\text{exp}}$ (`E0534`; a caller's plain `-> T` target may receive a freezable `-> new T` result).
2. **Effects**: Every effect in $C_{\text{act}}$ appears in $C_{\text{exp}}$ (after transparent expansion of `eff Alias = A + B` aliases, unification into an effect row parameter `<@E>`, or open `@..` / `@&`, subject to `@no(...)` exclusions).
3. **State & captures**: Every non-pure state/capture obligation in $C_{\text{act}}$ is permitted by $C_{\text{exp}}$ (`&..` / `@&` opens state obligations):
   - `&no(up)` marks strictly zero-capture callables (no outer runtime local captures, lowered directly to bare C function pointers in `ffi(c)`); `&detach` marks thread/fiber-detached callables capturing only immutable `Portable` static/GC values with no stateful outer effect handlers (`&no(up) <: &detach <: fn()`, both `Portable` / non-thread-pinned); `&detach(mut)` is a parameter-only fork-join state clause (`E0538` outside direct function parameter types) admitting pairwise-disjoint `mut`/`ref`/`let` `Portable` captures (forbidding `^mut`, `ThreadPinned`, and stateful outer handlers; `&no(up) <: &detach <: &detach(mut)`, while `&detach(mut)` never coerces to plain `fn()` or `&detach`, and plain `fn()` never coerces to `&no(up)`, `&detach`, or `&detach(mut)`, `E0534`).
   - `&env` marks callables whose return value or stored output carries a newly constructed or propagated escaping live (`var`/`ref`/`mut`/`^mut`) closure environment (`fn() <: fn() &env`, while `fn() &env` never coerces to plain `fn()`, `E0534`; `&..` and `@&` accept `&env`). Pure immutable captures and non-escaping local closures never require `&env`.
   - `&up(ref)` admits pure or read-only observer closures callable via `ref`.
   - `&up` (and `&up(mut)` / `&up(^mut)`) admits mutable closure environments; invoking an `&up` callable requires a `mut` or `^mut` path and exercises the callable's writable authority (`E0527`).
   - `Ctl<F>` is covariant in its inner callable signature `F` (never matches ordinary `fn(...)`, `E0301`), with the same contravariant parameter, covariant return, effect/state bounding, and direct-root consumption rules (`Ctl::resume(k, ...)` consumes `k`, `E0549` on reuse; projected `Ctl::resume(rec.k)` fails `E0548`; direct `k(...)` fails `E0338`).
   - Pure module constants and pure immutable captures reduce to empty state; return-source relations remain checked.

```ebnf
CallableType        ::= [ "linear" ] "fn" "(" [ ParameterTypeList ] ")" [ CallableAnnot ] "->" ReturnType
ParameterTypeList   ::= ParameterTypeItem { "," ParameterTypeItem } [ "," ]
ParameterTypeItem   ::= [ ParameterMode ] ( ValueName ( ":" TypeExpression { StaticProof } | StaticProof { StaticProof } ) | TypeExpression { StaticProof } )
CallableAnnot       ::= "@&"
                      | EffectAnnot [ "@.." ] [ CallableStateAnnot ]
                      | "@.." [ CallableStateAnnot ]
                      | CallableStateAnnot
CallableStateAnnot  ::= "&.." | ClosedCallableState
ClosedCallableState ::= CallableStateClause { CallableStateClause }
CallableStateClause ::= "&env" | "&up" | "&up(" ( "ref" | "mut" | "^mut" ) ")" | "&no(" "up" ")" | "&detach" | "&detach(" "mut" ")"
```

### Anonymous Functions, Trailing Closures, and Projection Accessors

Anonymous closures (`\... -> ...`) and shorthand projection accessors (`\.field`, `\?.field`) attach cleanly as trailing arguments after `(...)` or directly after a callee:

```ril
type Dept = .{ name: str, code: (str, int) }
type Org  = .{ title: str, dept: ?Dept }

mut fn with_tx<T>(mut log: []str, body: fn(mut []str) @& -> !<T, str>) -> !<T, str> {
    Array::push(mut log, "begin")
    let out = body(mut log)?
    Array::push(mut log, "commit")
    Ok(out)
}

fn test_closures_and_accessors() -> !<int, str> {
    let orgs = [
        Org.{ title: "Core", dept: Some(Dept.{ name: "Infra", code: ("INF", 10) }) },
        Org.{ title: "Labs", dept: None },
    ]
    let _: bool = (orgs |> Array::map \.title) == ["Core", "Labs"]
    let _: bool = (orgs |> Array::map \.dept?.code.1) == [Some(10), None]
    let _: bool = ([1, 2, 3] |> Array::map \x -> { x * 2 } |> Array::filter \x -> { x > 2 }) == [4, 6]
    let mut log: []str = []
    let code = log |> mut with_tx \mut entries -> {
        Array::push(mut entries, "insert")
        Ok(200)
    }?
    let _: bool = log == ["begin", "insert", "commit"]
    Ok(code)
}
let _: bool = test_closures_and_accessors() == Ok(200)
```

- **Closure Body Termination**: When `{` immediately follows `->`, `AnonFnBody` parses as a self-delimited `Block` ending at `}`; non-block bodies parse as `Expression`.
- **Trailing Closures**: A `CallExpr` or `PipelineStep` may pass its final callable argument as a trailing `AnonFnExpr` or `AccessorExpr` after `(...)`—or omit `()` when no other arguments remain (`Panic::recover \-> { ... }`, `Io::captured \-> { ... }`). Postfix `?` and outer `|>` attach directly after a block-bodied trailing closure.
- **Shorthand Projection Accessors (`\.field`, `\.0`, `\._`, `\?.field`, `\?._`)**: Desugar to unary pure closures (`\x -> x.field`, `\x -> x.0`, `\x -> x._`, `\x -> x?.field`, `\x -> x?._`) over records, tuples, and accessible nominal wrappers (`E0336` unknown field, `E0312` tuple index out of bounds, `E0301` non-nominal `._`, `E0308` sealed representation, `E0337` on sums, collections, or primitives). Any `?.` segment lifts the result to `?T` (flattening nested options).

```ebnf
AnonFnExpr    ::= "\" [ AnonParams ] [ EffectAnnot ] [ StateAnnot ] "->" AnonFnBody
AnonFnBody    ::= Block | Expression
AnonParams    ::= AnonParam { "," AnonParam } [ "," ]
AnonParam     ::= MetaParam
                | [ ParameterMode ] UnmodifiedPattern [ ":" TypeExpression ] [ "=" Expression ]
AccessorExpr  ::= "\" AccessorNav AccessorField { AccessorNav AccessorField }
AccessorNav   ::= "." | "?."
AccessorField ::= FieldLabel | TupleIndex | Wildcard
```

### Closures and Lexical Environments

Closures infer captures from body uses while preserving each retained source's concrete mode and provenance:

```ril
type CounterCell = .{ var value: int }
type Step = fn() &up -> int

fn make_adder(k: int) -> fn(int) -> int { \x -> x + k }

^mut fn make_counter(^mut cell: CounterCell) &env -> new(^mut cell) Step {
    \-> {
        cell.value += 1
        cell.value
    }
}

fn make_private_counter() &env -> new Step {
    var count = 0
    \-> {
        count += 1
        count
    }
}

fn test_counter() -> () {
    let add5 = make_adder(5)
    let mut c = CounterCell.{ var value: 0 }
    let ^mut step = make_counter(^mut c)
    let mut priv = make_private_counter()
    let _: bool = add5(3) == 8 && step() == 1 && step() == 2 && c.value == 2 && priv() == 1 && priv() == 2
}
test_counter()
```

- **Implicit pure captures & live `&env` provenance**: Returning a closure capturing only deeply immutable values or module constants requires no `&env` or extra state clause; returning or publishing a closure carrying any live (`var`/`ref`/`mut`/`^mut`) environment requires `&env` (`E0510` if omitted, `E0529` if no live closure environment escapes), and any retained outer `^mut` or `ref` parameter is also recorded in `-> new(^mut cell)` / `-> new(ref cell)` (`E0510`). Closures never implicitly capture enclosing `with` handlers; all invoked `@Eff` effects remain in the closure's signature and dispatch dynamically on the caller's stack.
- **Local writable captures (`E0510`)**: Binding a newly created closure that captures an outer `let mut` local in writable mode into a local variable creates a second writer alongside that local and requires explicit `let ^mut` (inline non-stored callbacks such as a single `with` arm hold scoped access directly).
- **Callable targets**: Pure immutable captures still match pure `fn(...) -> ...` targets; live `ref` observer closures match `&up(ref)`; mutable closures match `&up`. Closures cannot capture linear `Ctl<...>` continuations (`E0625`).

### Anonymous Generalization and Fixed Storage

```ril
let identity = \x -> x
let read_id  = \r -> r.id
let _a: int = identity(42)
let _b: str = identity("ril")
let _sum: int = read_id(.{ id: 1, name: "a" }) + read_id(.{ id: 2, ok: true })
-- var poly_slot = \x -> x              -- Error [E0344]: reassignable storage requires a fixed concrete type
```

- **Local generalization**: Pure anonymous functions bound by local `let` generalize unresolved unconstrained parameters and open record-tail constraints, instantiating independently at each call site.
- **Contextual propagation & fixed concrete storage (`E0344`)**: Expected types propagate inward to empty array/map literals (`[]`, `[:]`), anonymous closures, sum constructors (`Ok(1)`), and `if`/`match` arms. Reassignable `var` slots, array/map elements, record fields, and escaping runtime values require fixed concrete types (`E0344` if undetermined).
- **Multi-`?` error join (`E0344`)**: When an unannotated closure contains multiple `?` sites over `!<_, E_i>`, its inferred error type is the unique greatest sum $E_{\max} \in \{E_i\}$ under $\preceq_{\text{sum}}$ (`E0344` if none dominates and no contextual `CallableType` supplies the target).

---

## Access Modes, State, and Provenance

### Complete Provenance and Required Annotations

Access modes, sources, state clauses, captures, and effects are static judgments verified modularly across call boundaries with no runtime representation. Named functions spell their access-mode prefix (`ref fn`/`mut fn`/`^mut fn`), minimal `@Eff`, state clauses (`&up(...)`, `&env`, `&no(up)`, `&detach(...)`), and return provenance (`-> new(ref y, ^mut z)`, `-> ref(...)`, `-> ^mut(...)`, `-> via(...)`); anonymous closures infer them automatically.

### Deep Immutability

Plain `let`, `var`, plain parameters, and plain collection elements hold **deeply immutable snapshots**: no surviving writable alias (`mut` / `^mut`) or live `ref` view may reach the stored graph (`E0535`). On a frozen snapshot, declared `var`/`mut`/`ref` member modes stay inactive (`E0520` on write).

```ril
type Cell = .{ var count: int }
let mut live = Cell.{ var count: 1 }
-- let bad_snap = live                 -- Error [E0535]: 'live' has surviving write authority
let snap = clone(ref live)             -- OK: isolated snapshot frozen into 'let'
let mut copy = clone(snap)             -- OK: 'clone' returns isolated 'new Cell'
copy.count = 99
let _: bool = live.count == 1 && snap.count == 1 && copy.count == 99
let ^mut shared = live
let mut holder = .{ ^mut cb: \-> { shared.count += 1; shared.count } }
-- let mut bad_holder = .{ mut cb: \-> { shared.count += 1; shared.count } } -- Error [E0510]: retains '^mut'
let _: bool = (holder.cb)() == 2
-- let _ = clone(ref holder)           -- Error [E0530]: cannot clone mutable closure authority
```

- **`clone(value)` / `clone(ref live)`**: Deep-copies a `Composite` graph (preserving internal aliases and cycles) into an isolated `new T`.
- **Clonability restrictions**: Fails `E0301` on value-type or callable roots and on graphs containing `Ctl<...>` continuations. A contained reusable callable copies with its immutable captures; a contained callable with a live capture fails `E0530`.

### New-Qualified Locals and Mode-Preserving Reception

```ril
type Buffer = .{ mut items: []int }
type Cell = .{ var v: int }

fn build_buffer() -> new Buffer {
    let mut b = Buffer.{ mut items: [] }
    b.items |> mut Array::push(1)
    b                                  -- Exiting-scope promotion: local write stays local, returns 'new Buffer'
}
mut fn touch_and_keep(mut r: .{ var hits: int, ^mut c: Cell }) -> ^mut(r) Cell {
    r.hits += 1
    r.c
} -- '^mut' member stays shared through 'mut' param

let mut b1 = build_buffer()
b1.items |> mut Array::push(2)
let _: bool = len(ref b1.items) == 2
let mut b2: Buffer = {
    let mut staged = Buffer.{ mut items: [10] }
    staged.items |> mut Array::push(20)
    staged                             -- Block tail promotes 'staged' to unbound 'new Buffer'
}
b2.items |> mut Array::push(30)
let _: bool = len(ref b2.items) == 3
let mut c0 = Cell.{ var v: 1 }
var ^mut slot = Cell.{ var v: 0 }          -- Fresh 'new' init still requires a reachable shared replacement
slot = ^mut c0
slot.v += 4
let _: bool = c0.v == 5
-- fn bad_mid_scope() -> () { let mut x = Cell.{ var v: 1 }; let mut y = x } -- Error [E0510]: mid-scope alias requires '^mut'
-- fn bad_var_exit() -> new Cell { var mut c = Cell.{ var v: 1 }; c = Cell.{ var v: 2 }; c } -- Error [E0546]: 'var mut' cannot promote
-- fn bad_share(mut c: Cell) -> ^mut(c) Cell { c } -- Error [E0528]: call-scoped 'mut' cannot create '^mut'
```

- **Pure `new` & exiting-scope promotion**: `new` designates an unbound freshly constructed `Writable` graph (constructors, `clone`, `-> new` calls, `new` parameters). At the tail of a block or `return` expression, a pinned `let mut` local (or `new` parameter) declared in that exiting scope whose `new` subgraphs have no surviving outside aliases—as well as an inline closure capturing only dying locals of that exiting scope with zero surviving outer, `defer`, retained, or sibling references—automatically promotes to unbound exclusive `new`, both directly (`b`, `return b`) and inside passive exit constructors (`Ok(b)`, `Some(b)`, `.{ buf: b }`, `Counter::(.{ next: \-> { n += 1; n } })`, `[b]`, `(a, b)`, `Wrap::(b)`), provided sibling arguments do not overlap (`E0510`; mid-scope local closure bindings such as `let mut step = \-> ...; Counter::(.{ next: step })` do not promote).
- **Mid-scope bindings**: Mid-scope `new` handoff does not exist; binding a second writable handle to an existing live local requires explicit `let ^mut` (`E0510`). Reassignable `var mut` locals never promote to `new` (`E0546`).
- **Return & local reception**: Named `fn`s returning a `new` `Writable` value declare `-> new T` (`E0544`).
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
| `^mut p` parameter / handler binder | Surviving writable retention beyond call/arm scope (root `-> ^mut(p)`, `-> new(^mut p)`, store into another parameter, or escaping closure; mutating `p` alone without retention fails `E0527`) |
| `^mut expr` sharing marker | Target requires shared writable authority (`let ref r = ^mut src` fails `E0527`) |
| Contextual callback `_` / `_name` | Named `fn` and standalone closures enforce `E0527` on `_`/`_name`; an `AnonFnExpr` checked directly against an expected `CallableType` (`run_hook(mut c) \mut _ -> ()`, `with Eff::op = \mut _ -> ...`) exempts `_`/`_name` |

Declared record/collection member schemas (`type Box = .{ var count: int }`) carry no independent `E0527` obligation.

```ril
type Cell = .{ var count: int }

mut fn run_hook(mut cell: Cell, hook: fn(mut Cell) -> ()) -> () { hook(mut cell) }
^mut fn keep(^mut cell: Cell) -> ^mut(cell) Cell { cell }

let mut c = Cell.{ var count: 5 }
run_hook(mut c) \mut _ -> ()                   -- OK: contextual callback '_' exempt from E0527
let ^mut kept = keep(^mut c)
kept.count += 1
let _: bool = c.count == 6
-- var idle = 1                                -- Error [E0527]: 'var' never reassigned on any reachable path
-- fn read_only(mut x: Cell) -> int { x.count } -- Error [E0527]: 'mut' parameter has no writable use
-- fn temp_only(^mut x: Cell) -> () { x.count += 1 } -- Error [E0527]: '^mut' parameter is never retained
-- fn loop_mut(mut x: Cell) -> () { loop_mut(mut x) }     -- Error [E0527]: circular recursive forwarding
-- let ^mut unshared = Cell.{ var count: 0 }; unshared.count += 1 -- Error [E0527]: unshared root needs 'let mut', not '^mut'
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
let _: bool = reset_node(Node.{ var val: 9 }) == 0
```

- **Local Containment**: Writes and `^mut` sharing confined to non-escaping local `var` / `let mut` allocations—and writes confined to the `new` subgraphs of a `new` parameter—stay local; the function remains outwardly pure.
- **Parameter Observation, Mutation & Shared Retention**: Observing (`ref`), mutating (`mut`), or sharing (`^mut`) a parameter or live outer capture is surfaced in both the declaration header (`ref fn` / `mut fn` / `^mut fn`) and its parameter/capture mode (`E0527` requires reachable writable use on `mut` parameters and surviving retention on `^mut` parameters). Returning a container or closure retaining existing live (`ref y`) or shared writable (`^mut z`) sources records them in `-> new(ref y, ^mut z) T` (`E0510` if omitted; root `-> ^mut(x) T` already accounts for its own retention; escaping live closure environments also record `&env`).
- **Contained Immutable Sources**: Plain deeply immutable parameters are omitted from `-> new(...)` (`E0529` if written) while remaining tracked internally in function summaries to enforce `E0522` / `E0548`.
- **Minimal Annotations (`E0529: ExcessiveStateAnnotationError`)**: Named `fn` declarations must not spell unnecessary `ref fn`/`mut fn`/`^mut fn` prefixes, `&up(...)`, `&env`, `-> via(...)`, or `-> new(...)` entries not exercised by the body.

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
    let _: bool = total == 17
    out
where
    fn transform(x: int) -> int {
        x * global_factor + offset     -- Pure module constant and immutable outer 'let' need no '&up'
    }
    mut fn add_total(n: int) &up(var total) -> () {
        total += n                     -- Reassigning outer 'var' spells '&up(var total)'
    }
    -- fn bad_up(x: int) &up(ghost) -> int { x }      -- Error [E0538]: unknown outer source 'ghost' in '&up(...)'
    -- fn idle_up(x: int) &up(offset) -> int { x }    -- Error [E0529]: '&up(offset)' is redundant for immutable 'let'
}
let _: bool = scale_all([1, 2], 4) == [7, 10]
```

- **Local capture forms (`&up(...)`, `E0538`, `E0529`)**: List captured outer live bindings with their mode: `&up(limit)` (`var` read), `&up(var acc)` (`var` reassignment), `&up(ref view)`, `&up(mut buf)`, `&up(^mut shared)`. Empty `&up()` or malformed groups fail `E0538`; unused items or pure immutable outer `let` bindings in `&up(...)` fail `E0529`.
- **Module & `sub` constants (`E0906`)**: Module-level and `sub`-level functions never carry `&up(...)` because top-level forbids mutable or live state (`E0906`) and reading pure `let` / `meta let` constants requires no state annotation.

- **Detachment clauses (`&no(up)`, `&detach`, `&detach(mut)`, `&detach(x)`, `E0538`, `E0534`, `E0523`, `E0301`, `E0607`)**: `&no(up)` asserts zero outer captures; `&detach` / `&detach(mut)` isolate callable parameters from outer thread-local `Sys::Arena` frames and enforce portable/disjoint capture and pure-outer-handler contracts; `&detach(param, ...)` on a named function declaration forbids passing scoped handles or local-arena values into the named parameters (`E0607`).

- **Live closure environments (`&env`, `E0510`, `E0529`)**: Named functions returning or publishing a closure (or composite containing a closure) that captures live (`var`/`ref`/`mut`/`^mut`) state—including internal `var`/`let mut` locals sealed inside a returned factory closure—declare `&env` (`E0510` if omitted, `E0529` if no live closure environment escapes; `&env` propagates transitively across calls returning that callable).

```ebnf
StateAnnot         ::= StateClause { StateClause }
StateClause        ::= "&env"
                     | "&no(" "up" ")"
                     | "&detach"
                     | DetachStateGroup
                     | CapturedStateGroup
DetachStateGroup   ::= "&detach(" DetachItemList ")"
DetachItemList     ::= ValueName { "," ValueName } [ "," ]
CapturedStateGroup ::= "&up(" StateItemList ")"
StateItemList      ::= StateItem { "," StateItem } [ "," ]
StateItem          ::= [ StateMode ] ValueName
StateMode          ::= "var" [ "mut" | "^mut" | "ref" ]
                     | "mut" | "^mut" | "ref"
```

### Exclusivity and Authority-Escalation Matrix

At every call and assignment, Ril checks potentially overlapping mutable/live source sets (immutable snapshots carry zero live sources). Concrete access modes match exactly (`^mut` arguments and elements require `^mut` targets); source-overlap checks do not relax mode matching.

```ril
type Box = .{ var n: int }
eff Tick { fn step() -> () }

mut fn swap_add(mut a: Box, mut b: Box) -> () { a.n += b.n; b.n += 1 }
mut fn observe_mut(mut a: Box, ref b: Box) -> int { a.n += 1; b.n }
mut fn bump(mut a: Box) -> () { a.n += 1 }
mut fn bump_eff(mut a: Box) @Tick -> () { Tick::step(); a.n += 1 }
^mut fn pair_shared(^mut a: Box, ^mut b: Box) -> new(^mut a, ^mut b) [^mut; 2]Box {
    bump(mut a)                            -- OK: nested 'mut' call has no overlapping live participants
    [^mut a, ^mut b]
}
mut fn take_shared(mut a: Box, new xs: [^mut]Box) -> int {
    a.n += 1
    if len(ref xs) > 0 {
        xs[0].n += a.n
        xs[0].n
    } else {
        a.n
    }
}

fn test_exclusivity() -> () {
    let mut x = Box.{ var n: 1 }
    let mut both = pair_shared(^mut x, ^mut x) -- OK: two '^mut' params may alias the same source
    both[0].n += 1
    let _: bool = x.n == 3
    -- swap_add(mut x, mut x)              -- Error [E0523]: overlapping mut-mut sources
    -- let _ = take_shared(mut x, [^mut x]) -- Error [E0523]: 'mut' overlaps 'new' carrying '^mut x'
    -- let _ = observe_mut(mut x, ref x)   -- Error [E0524]: overlapping mut-ref hazard
    -- fn bad_downgrade(^mut b: Box) @Tick -> ^mut(b) Box { bump_eff(mut b); b } -- Error [E0523]: '^mut' downgrade across '@Tick'
    -- let mut bad_elems: [mut]Box = [Box.{ var n: 1 }] |> \xs: []Box -> xs -- Error [E0522]: container element mode escalation

    let snap = Box.{ var n: 7 }
    let mut left: []Box = [snap]
    let mut right: []Box = [snap]
    Array::push(mut left, snap)
    Array::push(mut right, snap)           -- OK: shared immutable snapshot has zero live sources
    let mut y = Box.{ var n: 3 }
    let _: bool = len(ref left) == 2 && take_shared(mut x, [^mut y]) == 8 && y.n == 8
    let mut items = [1, 2, 3]
    Array::push(mut items, 4)
}
test_exclusivity()
```

- **Shared `^mut` aliasing & captures**: Two `^mut` parameters (or a `^mut` capture and `^mut` parameter) may alias the same entry object; each still requires retention (`E0527`), and passing one as a nested `mut` requires no overlapping live arguments or captures (`E0523`/`E0524`). A read-only capture checks overlap with writable parameters at the enclosing call boundary.
- **Container vs. member `mut` & disjoint element indexing**: Passing a container as `mut` preserves the mode of an existing `^mut` member; passing that member directly as `mut` requires exclusive access to its reachable writers during the call. At a call site passing two `mut` element projections `mut xs[i]` and `mut xs[j]` of the same exclusive `mut` array with `Mode::Mut` elements (`[mut]T`) and no enclosing `^mut` boundary, region overlap (`E0523`) is discharged whenever the solver proves `i != j` (`std/array` wraps this as `Array::pair_mut(mut xs, i, j, \mut a, mut b -> ...)`).

| Violation | Diagnostic |
| :--- | :---: |
| Writing through immutable or `ref` access, or binding immutable/`ref` data as `mut`/`^mut` | `E0520` |
| Destructuring pattern requesting `mut`/`^mut` from an immutable/`ref` subject or immutable field | `E0521` |
| Upgrading existing immutable/`ref`/`^mut` container or sum constituents to unshared `[mut]`/`mut` modes | `E0522` |
| Overlapping `mut` with `mut`, `^mut`, `new` (carrying `^mut` sources), or an active `with` write hold; or downgrading `^mut` to call-scoped `mut` across unhandled `@ctl`, open `@..`, or unhandled `@Eff` | `E0523` |
| Overlapping `mut` with `ref`, plain observation, `new` (carrying `ref` sources), or an active `with` hold; or downgrading `^mut` to call-scoped `ref` across unhandled `@ctl`, open `@..`, or unhandled `@Eff` | `E0524` |
| Returning `mut` / `^mut` / `new` authority from immutable/`ref` or call-scoped `mut` sources | `E0528` |

### Access Mode Inference with via

`via` binds static access-mode parameters over parameter or member schemas; named functions declare `-> via(a | b) T` (and `CallableType` / `with fn` declare `-> via T`) to derive the return mode (`plain`, `ref(...)`, `^mut(...)`, `new`) and return provenance while keeping `T` explicit.

```ril
type Cell = .{ var count: int }

fn relay<T>(via item: T) -> via(item) T {
    let via local = item
    local
}

let plain = relay(Cell.{ var count: 1 })
let mut live = Cell.{ var count: 2 }
let ref view = relay(ref live)
let _: bool = view.count == 2
live.count = 3
let mut fresh = relay(Cell.{ var count: 12 })
fresh.count += 1
let _: bool = plain.count == 1 && live.count == 3 && fresh.count == 13
-- fn bad_via(x: Cell) -> via(x) Cell { x }     -- Error [E0412]: '-> via' requires 'via' parameter
-- fn bad_via_bare<T>(via x: T) -> via T { x }  -- Error [E0545]: named '-> via' requires explicit source(s)
-- fn bad_scalar(via n: int) -> int { n }       -- Error [E0550]: redundant 'via' on value type 'int'
```

- Named callables writing `-> via(a | b) T` require an explicit `via` parameter (root `via x: U`, composite `[via]U` / `[K: via V]` / `.{ via f: U }`, or `via`-returning callback parameter) in their own parameter list (`E0412`) and must name the exact contributing source parameter(s) (`E0545` if omitted or invalid, `E0529` if unused).
- In a `CallableType` parameter (`via cb: fn(...) ... -> via T` or `cb: fn(via A) ... -> via T`), `with fn`, or closure inside a `via` template, bare `-> via T` and `let via` bind to the callable's own or enclosing `via` parameter (`E0412` if none is in scope).

#### Member Modes and Implicit Schema Parameters

`via` in composite parameter schemas (`[via]T`, `[K: via V]`, `.{ via item: T }`) binds an implicit member-mode parameter from the caller's schema:

```ril
type Cell = .{ var v: int }
fn first_val(via xs: [via]Cell) -> int {
    if len(ref xs) > 0 { xs[0].v } else { 0 }
}

let snap: []Cell = [Cell.{ var v: 1 }]
let mut live: [mut]Cell = [Cell.{ var v: 2 }]
live[0].v += 1
let _: bool = first_val(snap) == 1 && first_val(ref live) == 3
-- 'new' reception chooses access modes for 'new' subgraphs without synthesizing 'var':
let mut editable: [mut]Cell = [Cell.{ var v: 10 }]
editable[0].v += 5
let _: bool = editable[0].v == 15
-- let mut bad_var: .{ var x: int } = .{ x: 1 } -- Error [E0357]: record literal requires explicit 'var' field modifier
```

- Concrete member/element modes match supplied modes exactly (`E0357`). `new`-qualified reception selects access modes (`plain`, `mut`, `^mut`, `ref`, with `[ref]T` / `[K: ref V]` elements requiring explicit `ref` expressions and record literal fields declaring `ref`/`^mut` on the field left) for `new` subgraphs while existing-source modes stay fixed.

#### Inference Domains and Signature Completion

A `via` axis ranges over `{plain, ref, mut, ^mut, new}` compatible with `T` and all body uses. With multiple `via` parameters, the inferred domain consists of valid **joint** mode assignments:

```ril
type Cell = .{ var v: int }
mut fn bump_and_read(mut a: Cell, ref b: Cell) -> int {
    a.v += 1
    a.v + b.v
}

-- Passing 'a' as 'mut' and 'b' as 'ref' excludes the joint assignment (^mut, ^mut):
mut fn step_pair(via a: Cell, via b: Cell) -> int {
    bump_and_read(mut a, ref b)
}

let mut c1 = Cell.{ var v: 1 }
let c2 = Cell.{ var v: 10 }
let _: bool = step_pair(mut c1, c2) == 12
-- let ^mut s1 = c1; let ^mut s2 = c1; let _ = step_pair(^mut s1, ^mut s2) -- Error [E0524]: (^mut, ^mut) excluded
-- fn bad_single(via c: Cell) -> int { let _snap: Cell = c; 0 }             -- Error [E0550]: single-mode 'via'
```

- **Redundant `via` (`E0550`)**: Concrete value types (`via n: int`, `[via]int`, `<T: int | f64>(via x: T)`), open `&..` / `@&` / `&up(mut)` callback parameters (which are already mode-polymorphic), unused `via` parameters (except contextual callback `_`/`_name`), and `via` axes constrained to fewer than 2 distinct modes fail `E0550`.
- **Snapshot & member reception**: Using a `via` path as an immutable snapshot or passing a projected member (including to `derive`) restricts the domain to assignments permitting that reception.
- **Non-aliasing `via` inference**: When a proof or bounds check inside a `via` function relies on a `via` container parameter's length surviving across an open `@&` callback or `^mut` write, the compiler automatically constrains that `via` axis to exclude `^mut` (`Plain`/`New`/`Ref`/`Mut` remain accepted, rejecting `^mut` callers with `E0520`).
- **Implied provenance**: Return provenance implied solely by `via` instantiations is recorded in the template interface without redundant header clauses.

#### Preserving Reception and Forwarding

Within a `via` template, `let via` (and `if let via` / `let ... else via` / `match via`) preserves the instantiated mode and `new`/existing provenance of a `via`-dependent expression (`E0550` on fixed-mode expressions or zero-binder patterns like `let via _ = ...`):

```ril
type Box = .{ var v: int }
fn forward_box(via b: Box) -> via(b) Box {
    let via copy = b
    copy
}
ref fn read_mut(ref b: Box) -> int { b.v }

let mut live = Box.{ var v: 4 }
let ref r = forward_box(ref live)
let _: bool = read_mut(ref r) == 4                     -- Concrete non-'via' calls still require explicit markers (E0405)
live.v = 7
let _: bool = live.v == 7
```

#### Lexical Mode Templates and Closures

Closures inside a `via` function specialize their captured schemas and `-> via` returns per outer mode instantiation while enforcing standard capture, confinement, and exiting-scope `new` promotion rules:

```ril
type Box = .{ var v: int }
fn run_with<R>(via b: Box, f: fn(via Box) @& -> via R) -> via(f) R {
    let via local = b
    f(local)
}
let snap = Box.{ var v: 5 }
let mut live = Box.{ var v: 6 }
let _: bool = run_with(snap, \via x -> x.v) == 5 && run_with(ref live, \via x -> x.v) == 6
live.v = 7
let _: bool = live.v == 7
```

#### Inferred Interfaces and Callable Families

In higher-order parameter types, `fn(via T) @& -> via R` opens mode polymorphism independently of `@&` effect/state openness.
- A callable invoking a `via` callback records which joint mode offers occur together; any supplied callback must accept every offered assignment. At a higher-order call site expecting `fn(via T) ...`, a concrete function or closure (e.g. `fn(T) -> R` or `fn(ref T) -> R`) is accepted when its concrete parameter modes cover every offered mode at that call site (`E0520` otherwise; first-class callable values and container elements still require matching `via` signatures, `E0407`).
- Exported `via` interfaces retain normalized mode-to-signature summaries; restricting accepted modes, offering new incompatible callback combinations, or weakening result guarantees against a published baseline fails `E0552`.

### Functional Updates via Derive

`derive` is a keyword primitive expression with three unified surface forms that apply path-targeted copy-on-write updates to an immutable `Composite` snapshot and return an updated snapshot while leaving `base` unchanged:

- **Shorthand shadowing**: `derive name { ... }` binds a confined mutable draft of local variable `name` under the same identifier inside the block.
- **Explicit form**: `derive(expr, draft) { ... }` updates any snapshot expression `expr` under draft name `draft` (or `_` to ignore the draft binding).
- **Piped form**: `expr |> derive(draft) { ... }` updates piped snapshot `expr` under draft name `draft` (or `_`).

```ril
type Profile = .{ email: str, tags: []str }
type Account = .{ id: int, profile: Profile }

let base = Account.{ id: 1, profile: Profile.{ email: "a@ril.dev", tags: ["core"] } }
let next = base |> derive(draft) {
    draft.profile.email = "b@ril.dev"
    draft.profile.tags |> mut Array::push("admin")
}
let _: bool = base.profile.email == "a@ril.dev" && len(base.profile.tags) == 1
let _: bool = next.profile.email == "b@ril.dev" && next.profile.tags == ["core", "admin"]
-- Shorthand shadowing (for local bindings) and explicit forms:
fn set_email(user: Account, email: str) -> Account {
    derive user {
        user.profile.email = email
    }
}
let same_name = set_email(base, "c@ril.dev")
let explicit = derive(base.profile, draft) {
    draft.email = "d@ril.dev"
}
let _: bool = same_name.profile.email == "c@ril.dev" && explicit.email == "d@ril.dev"
-- Draft paths track replaced subtrees and updated callable contracts without mutating sources:
type Handler = .{ f: fn(int) -> int, tag: str }
let h0 = Handler.{ f: \x -> x + 1, tag: "v1" }
let h1 = h0 |> derive(draft) {
    draft.f = \x -> x * 10
    draft.tag = "v2"
}
let _: bool = (h0.f)(3) == 4 && (h1.f)(3) == 30 && h1.tag == "v2"
-- Rejected:
-- let _ = 42 |> derive(_) {}                     -- Error [E0536]: value type 'int' is not a Meta::Composite
-- var leak: ?(fn() &up -> str) = None
-- let _ = base |> derive(draft) { leak = Some(\-> draft.profile.email) } -- Error [E0607]: draft escapes derive
```

| `derive` rule | Requirement |
| :--- | :--- |
| Root eligibility (`E0536`) | `base` must be an immutable, non-linear `Composite` (including accessible nominal types, accessible nominal invariant types and Sigma dependent records re-verified at normal block exit (`E0323`; mid-block draft coercion fails `E0536`), and `sub`/`pkg`-sealed composite containers; value types, callables, linear types, sealed invariant types, and live `mut`/`^mut`/`ref` roots fail `E0536`). Works identically in runtime and compile-time (`meta`) evaluation |
| Draft path operations | Inside the `derive` block, the draft binding has plain type `T` with confined `mut` draft authority, permitting `draft.field = v` (regardless of `var`), tuple-slot updates `draft.0 = v`, `draft._` projection on accessible nominal types (`E0308` on `sub`/`pkg`-sealed representations), `match draft { Tag(mut p) -> ... }` in-place variant updates, and passing `mut draft` / `ref draft` to any eligible call-scoped function (including stdlib collections and sealed container methods) |
| Draft confinement & control flow (`E0607`, `E0616`, `E0707`) | Draft bindings, derived `ref`/`mut` paths, and capturing closures cannot escape the `derive` block via outer slots, `return`, `?`, or block results (`E0607`). Outer `ctl` operations (handled or unhandled) are prohibited (`E0616`; locally handled `ctl` inside the block is permitted). Early `return` or `?` exits the enclosing function, runs inner `defer`s LIFO, and aborts the draft without committing; jumping out via `recur(...)` fails `E0707` |
| Inserted values (`E0535`) | Values assigned to `draft` or passed alongside `mut draft` to a mutating callee must be deeply immutable or newly allocated inside the `derive` block and free of surviving outside writers (`E0535`) |
| Fixed shape (`E0336`, `E0312`) | The `derive` block must evaluate to `()` (or `never`), preserves record fields, tuple arity, and active sum tags of `T`, and forwards the block's direct effects and outer state obligations |

```ril
type nom Bag([]int)
let _t2 = (1, "a") |> derive(draft) { draft.0 = 2 }
let _b2 = Bag::([1, 2]) |> derive(draft) { draft._ |> mut Array::push(3) }
```

### Access Reception and Freeze Tracking

Every binding, parameter, collection/record member, and return validates its incoming access mode and provenance against the target schema:

| Target mode | Accepted input | Key diagnostics |
| :--- | :--- | :--- |
| Plain immutable | Plain deeply immutable value, or `new` result with freezable `new` subgraphs and deeply immutable existing-source boundaries | `E0535` (surviving writers or `ref` mode/sources) |
| Persistent `mut` (`let mut`, `mut` field, `[mut]T`) | Unshared writable authority or `new` subgraphs free of `^mut` constituents | `E0510` (unacknowledged alias), `E0522` (element mode escalation), `E0520` (immutable/`ref`) |
| Call-scoped `mut` parameter (`fn(mut p: T)`) | `mut` or `^mut` path under `mut path` / `\|> mut` | `E0406` (marker mismatch), `E0523`/`E0524` (call overlap) |
| Shared `^mut` (`let`/`var ^mut`, `^mut` field, `[^mut]T`) | Writable source (LHS `^mut` on bindings and record fields directly acknowledges sharing; `[^mut]T` elements and `var ^mut` reassignments mark `^mut` on the expression), or `new` `&up` closure retaining a `^mut` source | `E0510` |
| `let ref` / `var ref` | Pinned `let mut` source, non-`var` `ref` view, immutable shared object, or (`let ref` only) `new`-qualified composite / `&up(ref)` closure carrying live `ref` sources | `E0531` (`var`/`var ref` root), `E0543` (unanchored pure temporary), `E0604` (scope does not enclose `var ref`) |
| `new` target | Unbound `new`-qualified `Writable` expression (or exiting-scope promotion of a pinned `let mut` local or `new` parameter); chooses modes only for `new` subgraphs while preserving existing sources | `E0548`, `E0549` |

```ril
type Cell = .{ var v: int }
type Pair = .{ var mut first: [^mut]Cell, second: Cell }

fn freeze_after_replace(new p: Pair) -> new Pair {
    p.first = []                        -- Replaced edge drops its call-entry freeze requirement
    p                                   -- Exiting-scope promotion returns 'new Pair'
}

fn demo_reception() -> int {
    let mut a = Cell.{ var v: 1 }
    let b = Cell.{ var v: 2 }
    let out = freeze_after_replace(Pair.{ var mut first: [^mut a], second: b })
    a.v = 9
    len(out.first) + out.second.v + a.v
}
-- let mut box: .{ var ref slot: Cell } = .{ slot: cell } -- Error [E0357]: record literal requires explicit 'var ref' field modifier
-- box.slot = cell                                        -- Error [E0357]: reassignment to 'var ref' slot requires 'ref' expression
```

- **`ref` slots (`E0357`, `E0531`, `E0604`, `E0607`)**: Record literal `ref`/`var ref` fields declare `ref`/`var ref` on the field left (accepting a readable non-`var` source directly; repeating `ref` on the right-hand expression is legal but flagged by `redundant_binding_mode`), while `var ref` reassignments and `[ref]T` / `[K: ref V]` elements require `ref`-mode expressions on the right; storing a local live or temporary `ref` view into an existing mutable `ref` slot is rejected.
- **Freeze-requirement tracking**: Freezing a `new` (or `via`-instantiated `new`) input records which call-entry subgraphs must be freezable; an edge definitely replaced before the freeze drops that entry requirement and checks the replacement at the freeze point.
- **Non-circular recursive summaries (`E0527`)**: Mutually recursive functions and `via` mode families compute minimal consistent summaries over writes, captures, escapes, and effects. `new` qualification, isolation, local state containment, and reachable authority use require non-circular proofs (e.g. self-forwarding `fn f(mut c: Cell) -> () { f(mut c) }` fails `E0527`).

---

## Effects, Continuations, Deferred Cleanup, and Linear Obligations

### Effect Declarations and Handlers

Effects declare two explicit operation kinds dispatched dynamically along the active call stack to the nearest matching `with` handler:
- **`fn` operations (direct)**: Guaranteed call-and-return (zero continuation capture), permitted inside `defer`.
- **`@ctl` operations (one-shot algebraic)**: Capture a single-use, linear must-consume delimited continuation (`Ctl<fn(...) -> ...>`) up to the nearest enclosing matching `with` boundary (deep handler semantics).

```ril
eff Clock { fn now_ms() -> int }
eff Log {
    fn info(msg: str) -> ()
    fn warn(msg: str) -> ()
}
eff Yield<T> {
    fn emit(value: T) @ctl -> ()
}
eff Fail<E> {
    fn raise(err: E) @ctl -> never
}

fn fixed_clock() -> int { 1700 }

fn audit_event(name: str) @Clock @Log -> str {
    let ts = Clock::now_ms()
    Log::info("{ts}:{name}")
    "{ts}:{name}"
}

-- Statement-level 'with' governs the remainder of its enclosing block/function:
fn parse_or_default(s: str) -> int {
    with @ctl Fail<str>::raise = \_err -> 80
    if s == "" { Fail<str>::raise("empty") }
    8080
}

-- Limit handler scope to a sub-block with ordinary `{ with ...; body }`:
fn first_three_doubled(xs: []int) -> new []int {
    let mut out: []int = []
    {
        with @ctl Yield<int>::emit = \v, k -> {
            out |> mut Array::push(v)
            if len(ref out) < 3 { Ctl::resume(k) } else { Ctl::unwind(k) }
        }

        let _ = xs |> Array::map \x -> { Yield<int>::emit(x * 2); x }
    }
    out
}

fn test_effects() -> () {
    let mut lines: []str = []
    let mut warns: []str = []
    let ^mut step = \msg: str -> Array::push(mut warns, "warn:{msg}")
    let res = {
        with {
            Clock::now_ms = fixed_clock
            Log::info = \msg -> Array::push(mut lines, msg)
            Log::warn = mut step
        }

        let r = audit_event("login")
        Log::warn("retry")
        r
    }
    let _: bool = res == "1700:login" && lines == ["1700:login"] && warns == ["warn:retry"]
    let _: bool = parse_or_default("") == 80 && first_three_doubled([1, 2, 3, 4]) == [2, 4, 6]
}
test_effects()
```

```ril
-- Pure deterministic custom scheduler using 'with { ... }', mode-free linear 'Ctl<...>', and 'defer':
eff Scheduler {
    fn yield_now() @ctl -> ()
    fn spawn(work: fn() @Scheduler -> ()) @ctl -> ()
}
type sum Step {
    Done
    Yielded(Ctl<fn() -> Step>)
    Spawned(.{ child: fn() @Scheduler -> (), cont: Ctl<fn() -> Step> })
}
type sum TaskItem {
    Fresh(fn() @Scheduler -> ())
    Cont(Ctl<fn() -> Step>)
}

fn step_fresh(work: fn() @Scheduler -> ()) -> Step {
    with {
        @ctl Scheduler::yield_now = \k -> Step::Yielded(k)
        @ctl Scheduler::spawn     = \child, k -> Step::Spawned(.{
            child,
            cont: k,
        })
    }

    work()
    Step::Done
}

fn run_fifo(entry: fn() @Scheduler -> ()) -> () {
    let mut ready: []TaskItem = [TaskItem::Fresh(entry)]
    defer {
        recur {
            if len(ref ready) > 0 {
                let item = Array::remove(mut ready, 0)
                match item {
                    TaskItem::Cont(k)  -> Ctl::unwind(k)
                    TaskItem::Fresh(_) -> ()
                }
                recur()
            }
        }
    }
    recur @diverge {
        if len(ref ready) > 0 {
            let item = Array::remove(mut ready, 0)
            let outcome = match item {
                TaskItem::Fresh(f) -> step_fresh(f)
                TaskItem::Cont(k)  -> Ctl::resume(k)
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
-- Parent-stack arm dispatch (no self-reentrancy), effect aliases 'eff A = B + C', and generic separation:
eff Base     { fn get() -> int }
eff Label    { fn label() -> str }
eff Extended = Base + Label
eff Emit<T>  { fn send(v: T) -> () }

fn read_extended() @Extended -> str { "{Label::label()}={Base::get()}" }

let shadowed = {
    with Base::get = \-> 10
    {
        with {
            Base::get = \-> Base::get() + 5        -- Runs against outer 'with' stack: calls 10, returns 15
            Label::label = \-> "sum"
        }
        read_extended()
    }
}
let _: bool = shadowed == "sum=15"
let mut ints: []int = []
let mut tags: []str = []
{
    with {
        Emit<int>::send = \v -> Array::push(mut ints, v)
        Emit<str>::send = \v -> Array::push(mut tags, v) -- Distinct instantiation handled independently
    }
    Emit<int>::send(1)
    Emit<str>::send("a")
}
let _: bool = ints == [1] && tags == ["a"]
-- Rejected effect declarations, handler arms, boundaries, and active-hold conflicts:
-- let x = with { Clock::now_ms = fixed_clock }            -- Error [E0120]: 'with' is a statement, not an expression
-- with {}                                                 -- Error [E0120]: 'with { ... }' requires at least one arm
-- with { Clock::now_ms = \-> 1; Clock::now_ms = \-> 2 }   -- Error [E0622]: duplicate handler arm in single 'with'
-- with Yield::emit = \v, k -> Ctl::resume(k)              -- Error [E0623]: '@ctl' op requires '@ctl' arm prefix
-- with @ctl Clock::now_ms = fixed_clock                   -- Error [E0623]: 'fn' op forbids '@ctl' arm prefix
-- with Array::push = \_ -> ()                             -- Error [E0621]: module function is not an 'eff' op
-- with Log::warn = step                                   -- Error [E0405]: '&up' variable requires 'mut'/'^mut'
-- eff BadOpen { fn run(cb: fn() @.. -> ()) -> () }        -- Error [E0547]: open '@..', '&..', '@&' prohibited in 'EffectOpDecl'
-- fn bad_eff() @int -> () {}                              -- Error [E0620]: 'int' is not a declared effect label
-- fn bad_sys() @unknown -> () {}                          -- Error [E0620]: '@io' is the sole built-in system effect
-- fn bad_unused() @Clock -> () {}                         -- Error [E0626]: declared '@Clock' is never exercised
```

- **`with` statement forms & `with fn` (`E0120`, `E0534`, `E0623`)** (`with` is purely a statement; use `{ with ...; expr }` to scope handlers to a sub-expression):
  - *Single handler* (`with [@ctl] Op = [mode] expr`): governs the rest of the enclosing block (prior locals, `defer`s, and outer `with`s remain outside its boundary).
  - *Handler group* (`with { arm1; arm2; ... }`): installs one or more handler arms atomically in a single frame governing the rest of the enclosing block (`E0120` if empty or containing non-arm statements). Arm `@ctl` prefixes must match the op kind (`E0623`); arm RHSs evaluate once top-to-bottom in the outer handler environment before activating together (`E0535`/`E0548`/`E0549`).
  - *Scoped `with fn` invocation* (`with handler_call(...) [as pat]`): invokes a declared `with fn` helper with explicit call parentheses (`with Io::host()`, `with Task::scope() as mut scope`; omitting `()` fails `E0120`, targeting an ordinary closure-taking `fn` fails `E0534`). A `with fn` declaration lists the effects it provides in `@with(E1, E2, ...)` (composing transitively when one `with fn` invokes another), may register `with` handlers and `defer` cleanups in its body, and optionally returns a scoped capability (including `-> mut T`, `-> ref T`, `-> ^mut T`, or `-> new T`) bound via `as pat` for the remainder of the caller's block.
- **`EffectOpDecl` limits (`E0401`, `E0412`, `E0538`, `E0546`, `E0547`)**: Forbids `via` (`E0412`), `&up(...)` (`E0538`), and bare open `@..`/`&..`/`@&` on parameter/return `CallableType`s (`E0547`; explicit `<@E>` declared on `eff` is allowed). `@ctl` ops additionally forbid `mut` parameters, `ref` parameters on non-linear or `Writable` types (only read-only `ref` on immutable value-backed `linear` handle types such as `TcpStream`/`TcpListener`/`UdpSocket` is permitted, while `defer` cleanup stays armed across suspension), and `ref(...)`/`^mut(...)` root returns (`E0401`/`E0546`).
- **Dynamic stack dispatch**: Closures and `where`-local `fn`s do not capture outer `with` handlers; effects dispatch dynamically along the call stack. When `Eff::op(args)` matches handler frame `H`, `H`'s arm runs against `H`'s parent frame; for `@ctl` ops, frames from `H` (deep handler) to the `op` call site are captured in `k`, and `Ctl::resume(k, v)` (or `Ctl::resume(k)` for unit ops) splices that slice onto the resumer's stack.
- **`Ctl<F>` typing, `Ctl::resume`, & `Ctl::unwind` (`E0301`, `E0338`, `E0549`, `E0625`)**: Within a `with` boundary of answer type `R` (`K-JOIN` of body and `@ctl` arms), a `@ctl` arm receives mode-free `k` as its final parameter (`Ctl<fn() @E_res [&S_res] -> R>` when `OpRet ≡ ()`, else `Ctl<fn(OpRet) @E_res [&S_res] -> R>`). `Ctl<F>` (`meta[ThreadPinned, ConsumeOnly] pub linear type(sub) nom Ctl<F |> Signature>(F)` in `std/ctl`, re-exported in the prelude) is **must-consume (`E0625`)** and `sub`-sealed (`Ctl::(f)` and `k._` fail `E0308`), discharged once by `Ctl::resume(k, v)` / `Ctl::resume(k)` (`E0549` on reuse; direct `k(...)` fails `E0338`) or `Ctl::unwind(k)` (a `_` parameter runs `Ctl::unwind(k)` before the arm body). Both `Ctl::resume` and `Ctl::unwind` require direct application (`E0534` as first-class values). `Ctl::unwind(k)` (`E0301` on non-`Ctl<...>`) is `no_ctl`, unwinds `k`'s armed `defer`s LIFO, returns `()`, and charges `k`'s residual `&State`, `@io`, and `fn`-op `@Eff` labels.
- **Control-flow, escape & arm compatibility (`E0407`, `E0510`, `E0528`, `E0534`, `E0604`, `E0616`, `E0707`)**:
  - A nested-block `@ctl`-bearing `with` (`with @ctl ...` or `with { ... }`) or nested-block `@ctl`-providing `with fn` call forbids outer `return`/`recur(...)`/`?` (`E0707`); in a function's top-level block, `return e`/`?` completes that handler boundary with `e`.
  - Inside an arm, `k` participates in overlap checks (`E0523`/`E0524`); if `k` escapes the `with` boundary, outer captures must satisfy escaping-capture rules.
  - Deep handler arms run 0..N times and reject `Ctl<...>` (`E0301`/`E0549`). A `fn` arm checks against `fn(OpParams) @.. &up [Op.StateAnnot] -> Op.ReturnType`, forbidding unhandled outer `@ctl` (`E0616`) while keeping parameter/return modes and return provenance exact (`E0407`/`E0534`). Installing a handler charges its outward `@Eff` and `E0527` obligations.
- **Sealed effects, aliases, & effect labels (`E0308`, `E0313`, `E0612`, `E0618`, `E0620`–`E0622`, `E0626`)**: An effect declaration may seal handling and reflection to its defining scope (`eff(sub) Name`) or package (`eff(pkg) Name`), reusing the outer `sub`/`pkg` visibility rule of nominal and sum types (`E0308` when targeted by `with` or `Meta::operations` outside visibility). Sealed effects may omit their `{ ... }` body to declare zero-op capability effects (and add `@ctl` when the host runtime suspends on them, as in `pub eff(sub) Async @ctl` or `pub eff(pkg) Sync`). Effect aliases (`eff Name<...> = A + B`) expand transparently across `@Name`, `@no(Name)`, `@with(Name)`, `with Name = rec`, and `Meta::operations(<@Name>)` (`E0313` on cycles, `E0622` on duplicate/conflicting op names in a record handler). Generic instantiations (`Emit<int>` vs. `Emit<str>`) are distinct labels. Arms target declared `eff` ops (`E0621` on `fn`, `@io`, or behavior aliases) without duplicates (`E0622`); uncovered effects fail `E0612` (`E0618` for block-local `eff`), and unused declared effects fail `E0626`.

Leading `mut`/`ref`/`^mut` on an arm RHS parses as `ArgumentMode`, holding block-scoped read/write locks against freezing (`E0535`) and overlapping mutation (`E0523`/`E0524`/`E0537`):

| Arm RHS form | Accepted callables | Active hold & escape rules |
| :--- | :--- | :--- |
| *(omitted)* | Pure/stateless `fn`, `where`-local `fn`, newly constructed `new` reusable callables (`\... -> ...`, factory calls) | Activates holds on `&up(...)` of `where`-local `fn`; rejects bare `&up` variables (`E0405`/`E0520`) |
| `ref expr` | `&up(ref)` read-only observer callable | Establishes a scope-bound read hold |
| `mut path` | Mutable `&up` callable variable/path | Establishes a scope-bound write hold (`E0528`/`E0604` on escape) |
| `^mut path` | Shared writable `&up` callable path | Retains shared write authority (`E0510`/`E0528` on call-scoped `mut`) |

```ebnf
EffectDecl         ::= { MetaAttr } [ Visibility ] "eff" [ "(" RepVisibility ")" ] PascalCase [ GenericParams ]
                       [ "@" "ctl" ]
                       [ "{" [ EffectMemberList ] "}" ]
EffectAliasDecl    ::= { MetaAttr } [ Visibility ] "eff" PascalCase [ GenericParams ]
                       "=" EffectAtom { "+" EffectAtom }
EffectAtom         ::= SystemEffect | BehaviorName | EffectIdentifier
EffectMemberList   ::= EffectOpDecl { Separator EffectOpDecl } [ Separator ]
EffectOpDecl       ::= { MetaAttr } [ FnWriteMode ] "fn" ValueName "(" [ ParameterTypeList ] ")" [ EffectOpAnnot ] [ StateAnnot ] "->" ReturnType [ SignatureWhereClause ]
EffectOpAnnot      ::= EffectOpClause { EffectOpClause }
EffectOpClause     ::= "@" "ctl" | "@" ForbidClause
EffectAnnot        ::= EffectClause { EffectClause }
EffectClause       ::= "@" ( SystemEffect | BehaviorName | ForbidClause | WithEffectClause | EffectIdentifier )
ForbidClause       ::= "no" "(" ForbidAtom { "," ForbidAtom } [ "," ] ")"
ForbidAtom         ::= "all" | SystemEffect | BehaviorName | EffectIdentifier
WithEffectClause   ::= "with" "(" EffectIdentifier { "," EffectIdentifier } [ "," ] ")"
BehaviorName       ::= "gc" | "alloc" | "ctl" | "block" | "panic" | "abort" | "diverge"
SystemEffect       ::= "io"
EffectIdentifier   ::= { "Super" "::" } { PathSegment "::" } PascalCase [ GenericArgs ]
EffectOperationRef ::= { "Super" "::" } { PathSegment "::" } PascalCase [ GenericArgs ] "::" ValueName
WithStatement      ::= "with" ( HandlerArm
                              | "{" HandlerArm { Separator HandlerArm } [ Separator ] "}"
                              | Expression [ "as" WithParam { "," WithParam } ] )
WithParam          ::= [ ParameterMode ] UnmodifiedPattern [ ":" TypeExpression ]
HandlerArm         ::= [ "@" "ctl" ] EffectOperationRef "=" [ ArgumentMode ] Expression
                     | EffectIdentifier "=" [ ArgumentMode ] Expression
```

A record handler arm (`EffectIdentifier "=" [ ArgumentMode ] Expression`) binds all operations of a direct (`fn`-only) effect or user-effect alias (`eff Both = A + B`)—including generic instantiations and zero-op sealed effects (`with Sync = .{}`)—from a single record expression (anonymous record or transparent record alias; nominal wrappers unwrap explicitly via `._`). Extra record fields are ignored; missing operation fields fail `E0307`, non-record targets fail `E0301`, sealed effects outside visibility fail `E0308`, behavior/`@io` alias members fail `E0621`, conflicting op names fail `E0622`, and targeting an effect declared `@ctl` or containing any `@ctl` operation (or prefixing `@ctl`) fails `E0623`. All bound operations are installed together in one lexical handler frame.

### Built-in System Effect

The prelude predeclares `@io` as the sole lowercase built-in system effect label. Non-effect names after `@` fail `E0620`; targeting `@io` in `with` fails `E0621`.

| System effect | Purpose & handling boundary |
| :--- | :--- |
| `@io` | Host OS boundary effect serviced by the host runtime on `fn main` and bridged into capability effects by stdlib `with fn` `host` handlers (`with Io::host()`, `with Fs::host()`, `with Env::host()`, `with Time::host()`, `with Net::host()`, `with Process::host()`, `with Random::host()`, `with Os::host()`, `with Sync::host()`, `with AsyncIo::host()`) and `Task::host` |

### Structured Data Parallelism, Concurrency, and Asynchronous I/O

Multi-core data parallelism (`std/parallel`), memory-ordered atomics (`std/sys::Atomic`), portable synchronization primitives (`std/sync::{Mutex, Channel, SharedCell}`), structured M:N fiber concurrency (`std/task`), and zero-copy asynchronous I/O (`std/async_io`) build directly on Ril's static access modes, `alloc_region` provenance, one-shot `@ctl` effects, linear `defer` auto-disarm, and behavioral `@no(...)` lattice without introducing new keywords or lifetime annotations:

- **Portability & `@Sync` capability**: `Meta::is_portable(<T>)` and the refinement predicate `Meta::Portable` (re-exported as `Sync::Portable` and `Task::Portable`) statically reject thread-pinned handles (`Sys::Region`, `Sys::RegionToken`, `Ffi::Handle`, or types annotated with `meta[Meta::ThreadPinned]`), `Ctl<...>` continuations, capturing closures, and types containing live `ref`/`^mut` members (`E0301`). Hardware synchronization operations (`Sys::Atomic::{load, store, swap, fetch_add, fetch_sub, compare_exchange, fence}`, `Sys::Static::{lock, get, set, ring_push, ring_pop, ring_len}`, and `Sync::{Mutex, Channel, SharedCell}` operations) require `@Sync` (declared `pub eff(pkg) Sync` in `std/core`), bridged to `@io` via `with Sync::host()` or deterministically via `Task::sim`.
- **Scoped contiguous views & disjoint splitting (`Array::split_mut`, `Sys::Buffer::split_mut`)**: Call sites coerce `bytes` (unmarked) into read-only `ref []U8` / `ref [n]U8` / `ref []int` views and scalar `Sys::Buffer<E>` into both read-only `ref []T` / `ref [n]T` views and fixed-length mutable `mut [n]T` views via stack-backed zero-copy slice headers (forbidding resizable `mut []T`, `bytes` -> `mut`, and AoS `Sys::Buffer<FlatRecord>`). `Array::split_mut(mut xs, mid, \mut left, mut right -> ...)` splits any mutable fixed-length `[n]T` view (arrays or scalar `Sys::Buffer<T>`) at `mid |> WithinLen<xs>` into two disjoint fixed-length views `mut [mid]T` and `mut [n - mid]T` (zero-copy on native and C11 targets, forbidding structural resizing with `E0306` and rejecting outer `xs` aliasing via `E0523`). `Sys::Buffer::split_mut(mut buf, mid, \mut left, mut right -> ...)` splits any `Sys::Buffer<T>` (including AoS flat-record buffers) into disjoint `mut Sys::Buffer<T> |> LenEq<mid>` and `mut Sys::Buffer<T> |> LenEq<Len<buf> - mid>` views.
- **Fork-join data parallelism (`Parallel::join`)**: `Parallel::join(left, right)` executes two portable `@no(ctl, block)` branches in parallel across OS threads on native (both `@no(gc)` and GC via per-core 64 KiB Immix TLABs merged on join) and hosted C11 (and sequentially with identical semantics on freestanding C11, JS, and Python). Branches must have disjoint `mut`/`ref` captures (`E0523`), capture only portable non-`^mut` values (`E0301`), execute outside any enclosing thread-local `Sys::Arena` (`E0628` on uncontained allocation under `@no(gc)`), and cannot capture stateful outer handlers. If one branch panics, `Parallel::join` always waits for the sibling branch to finish before propagating the unwind.
- **Atomics, `Mutex`, `Channel`, and `SharedCell`**:
  - `Sys::Atomic` provides generic width-specialized must-consume `linear type(pkg) nom Atomic<T |> Target>` (`Target` = `bool | U8 | U32 | I32 | U64 | I64`; `IntTarget` for arithmetic) with stack-scoped `scoped<T |> Target>` passing a scoped `ref Atomic<T>` (non-escaping `E0528`), heap `create<T |> Target>`/`free` (`E0625` on leak), immortal `.bss` `static_cell<T |> Target>(init)` (`meta[Meta::StaticInit]`, restricted to module-level `let` initializers `E0906` and exposing a non-linear `ref Atomic<T>` view), and `ref`-taking `load`/`store`/`swap`/`fetch_add`/`fetch_sub`/`compare_exchange`/`fence` using default `Order::SeqCst` and compile-time ordering validation (`E0832`). On 32-bit freestanding C11 targets without hardware atomics (`__STDC_NO_ATOMICS__` or `-DRIL_FREESTANDING_SW_ATOMICS`), atomic RMW and 64-bit accesses automatically mask interrupts via `ril_irq_disable`/`ril_irq_restore`.
  - `Sys::Mmio` (`NativeSys`, valid in `--freestanding`) provides generic volatile register access (`read<T |> Target>`/`write<T |> Target>` over `Sys::Mmio::Target` = `U8 | U16 | U32`) under `@io @no(ctl, block)`, statically requiring the erased alignment predicate `Aligned<T>` (`(addr & (Meta::align_of(<T>) - 1)) == 0`) discharged by the solver's bit-alignment reasoning (`E0323`).
  - `Sys::Static` (`NativeSys`, valid in `--freestanding`) provides controlled `.bss` static storage slots (`critical_cell<T |> Meta::Flat>`, `ring_u8(meta cap)`) marked `meta[Meta::StaticInit]` and restricted to module-level `let` initializers (`E0906`). Static critical sections (`lock`, `get`, `set`) and IRQ-safe byte rings (`ring_push`, `ring_pop`, `ring_len`) require `@Sync @no(ctl, block)` (and `@no(ctl, block, panic)` inside `lock` callbacks) and compile to reentrant `ril_irq_disable`/`ril_irq_restore` on `--freestanding` (and reentrant mutexes on hosted targets).
  - `meta[Sys::Interrupt::("SYM")]` exports a zero-argument, non-generic, module/sub-level function returning `()` with `@no(alloc, ctl, block, panic, abort, diverge)` and at most `@io`/`@Sync` effects (`E0708`/`E0534`) as a bare-metal C11 interrupt vector `void SYM(void)`, eliding `RilCoreRuntime` stack allocation when unused.
  - On `--target c`, expressions whose operands and results are statically proved within `U32` or `I32` lower directly to native 32-bit `uint32_t` / `int32_t` C11 operations (including `Bits::*_u32` from `std/bits`).
  - `Sync::Mutex` guards a `Portable` value behind a must-consume `linear Mutex<T>` handle (`scoped` passing scoped `ref Mutex<T>` with `E0528` on escape, `create`/`free` with `E0625` on leak, and `ref`-taking `lock`/`try_lock`/`get`/`set`) whose critical sections require `@no(ctl, block, panic)` (`E0534`), eliminating lock poisoning and allowing mutex operations inside `Parallel::join` and `defer`.
  - `Sync::Channel::create<T |> Portable>(capacity)` returns `new !<(Sender<T>, linear Receiver<T>), AllocError>` (requiring explicit `close_receiver` consumption, `E0625`). `Sync::Channel` is the single adaptive channel across OS threads and fibers: `send`/`send_new`/`receive`/`receive_new` block OS threads under `Sync::host` / `@no(gc)` / `Task::blocking`, cooperatively suspend fibers (with full `Task::timeout`/`Task::race`/`Task::scope` cancellation) under `Task::host` / `Task::sim`, and interoperate seamlessly across both pools, while seeding implicit `@block` (rejected inside `Parallel::join`, `E0534`); `try_send`/`try_send_new`/`try_receive` are non-blocking. Values originating from local or `@no(gc)` caller arenas cannot enter `Mutex`, `Channel`, or `SharedCell` unless flat-copied (`E0607`); `send_new`/`receive_new` preserve isolated `new T` ownership. On `--target c --freestanding`, `Mutex`, `Channel`, `Parallel::available_parallelism`, and heap `Atomic::create` are statically rejected while stack `Atomic::scoped`, `.bss` `Atomic::static_cell`, `Sys::Mmio`, `Sys::Static`, `meta[Sys::Interrupt]`, `Array::split_mut`, `Sys::Buffer::split_mut`, and sequential `Parallel::join` remain available.
  - `Sync::SharedCell` (`@gc` required; statically rejected under `@no(gc)` / `--target c` with `E0628`) provides a lock-free RCU atomic snapshot cell (`SharedCell<T>`, `create`, `load`, `store`, and CAS-retry `update` typically constructing the next snapshot via `derive`, with automatic rollback on panic).
- **Structured M:N fiber concurrency (`std/task`)**: `Task` defines `@Task` (`fn yield_now() @ctl -> ()`), lexical `with Task::scope() as mut s`, `Task::spawn(mut s, task)`, `Task::await(task)`, structured `Task::join(left, right) -> (A, B)`, `Task::race(first, second) -> Winner<A, B>`, `Task::race_any(tasks: []TaskFn<T, @E> |> NonEmpty) -> (int |> InBounds<tasks>, T)`, `Task::timeout(ms, action) @Task @Time::Sleep -> Time::Timeout<T>`, `Task::wait_fd(ref fd, events) @Task @io -> !<U32, Sys::IoError>` (`NativeSys`), `Task::yield_now()`, `Task::blocking(work)` (`@no(ctl)`, `E0616`), epoch-based cooperative wake notification `Task::Notify` (`Notify`, `create`/`epoch`/`notify_all`/`wait_since`/`close`), and pure-Ril stateless-`Receiver` latest-snapshot `Task::Watch` (built directly on `Sync::SharedCell` + `Task::Notify`: `Sender<T>`, `Receiver<T>`, `Version(U62)`, `create`/`subscribe`/`send`/`latest`/`changed_since`/`close`). Tasks must capture only immutable `Portable` values with static/GC provenance (`E0523`/`E0301`/`E0607`) and cannot capture stateful local outer effect handlers (`E0523`). Exiting a `Task::scope` (normally, via `?`, or via panic) or losing a `Task::race`/`Task::race_any`/`Task::timeout` immediately cancels unfinished fibers and unwinds their armed `defer` cleanups in strict LIFO order. `Task::host` bridges `@Task`, `@Time::Timer`, and `@Sync` to the host M:N runtime (`corosensei` fibers + POSIX `poll` fd reactor + dedicated OS blocking pool on Native; Promise fibers on JS; `asyncio` + `to_thread` on Python); `Task::sim(seed, start_ms, action)` executes the identical code under a seeded deterministic discrete-event scheduler and virtual clock with zero `@io` (composing directly with `Net::sim` and `Process::signal_sim`). `std/task` requires `@gc` (`E0628` under `@no(gc)` / `--target c`).
- **Zero-copy asynchronous I/O (`std/async_io`)**: `AsyncIo` defines `@AsyncIo` (`submit_read`, `submit_write`, `fn wait(ref op: Operation) @ctl -> ()`, `finish`, `cancel`) over must-consume `linear Operation` handles (`E0625`). Transferring a linear `Sys::Buffer<U8>` into `submit_read`/`submit_write`, arming `defer(op) AsyncIo::cancel(op)`, suspending across `AsyncIo::wait(ref op)`, and synchronously calling `AsyncIo::finish(op)` statically disarms the `defer(op)` and reclaims the buffer in `Completion` or `Failure` with zero leaks even under timeout or race cancellation. `with AsyncIo::host()` bridges `@AsyncIo` to Linux `io_uring` (with portable zero-copy `poll`/`read`/`write` fallback and cooperative fiber yielding inside `Task::host`); because its `@ctl AsyncIo::wait` arm is strictly tail-resumptive and its op table is fixed-size, `AsyncIo::host` specializes to direct calls with zero coroutine stack and works under `@no(gc)`, `@no(alloc)`, and hosted `--target c`. `AsyncIo::sim(latency_ms, payload, action)` simulates completions deterministically over `@Time::Sleep` without `@io`.

### Deferred Cleanup Statements (`defer`)

`defer ( Block | Expression )` registers a block-scoped cleanup statement evaluated lazily at block exit in strict LIFO order alongside sibling `with` statements:

```ril
use std/io

pub type(sub) nom DbConn(.{ var open: bool, mut log: []str })

pub mut fn flush(mut c: DbConn) @Io::Console -> () {
    let count = len(ref c.log)
    Array::clear(mut c.log)
    Io::println("flushed {count} queries")
}
pub mut fn close(mut c: DbConn) @Io::Console -> () {
    c.open = false
    Io::println("closed")
}
pub fn acquire() @Io::Console -> new !<DbConn, str> {
    Io::println("connected")
    Ok(DbConn::(.{ var open: true, mut log: [] }))
}

fn run_query() @Io::Console -> !<int, str> {
    let mut conn = acquire()?
    defer close(mut conn)              -- Runs last on exit
    defer flush(mut conn)              -- Valid LIFO: flush(mut conn) runs before close(mut conn)
    defer Io::println("query finished") -- Runs first on exit
    conn.log |> mut Array::push("SELECT 1")
    Ok(1)                              -- Evaluates Ok(1) first, then runs defers in LIFO order
}
```

```ril
-- Unified LIFO stack with 'with', and '@.. @no(ctl)' direct-only open-effect callback check:
eff Trace { fn log(msg: str) -> () }

fn run_with_cleanup(cb: fn() @.. @no(ctl) -> ()) -> new []str {
    let mut events: []str = []
    {
        with Trace::log = \m -> Array::push(mut events, m) -- Above 'defer': covers 'defer' calls
        defer {
            Trace::log("cleanup")
            cb()                                           -- '@.. @no(ctl)' forbids ctl callbacks (E0616)
        }
        Trace::log("body")
    }
    events
}
let _: bool = run_with_cleanup(\-> ()) == ["body", "cleanup"]
-- Rejected deferred cleanup cases:
-- defer defer Io::println("x")        -- Error [E0120]: 'defer' is a statement, not an expression
-- defer \-> close(mut conn)           -- Error [E0301]: 'defer' body must have type '()'
-- defer { return 1 }                  -- Error [E0707]: control transfer cannot escape 'defer'
-- defer Yield::emit(1)                -- Error [E0616]: unhandled 'ctl' prohibited inside 'defer'
-- defer panic("fail")                 -- Error [E0628]: defer carries implicit '@no(ctl, panic)'
-- fn bad_loop(k: Ctl<fn() -> int>) -> () { recur 0..2 as i..n { if i < n { defer Ctl::unwind(k); recur((i + 1)..n) } } } -- Error [E0549]: outer linear 'k' in recur
-- fn missing_io() -> () { let mut c = DbConn::(.{ var open: true, mut log: [] }); defer close(mut c) } -- Error [E0612]
```

| `defer` aspect | Rule |
| :--- | :--- |
| Syntax & type (`E0120`, `E0301`, `E0720`) | Statement only (not an expression); body checks against `()` and must inspect any `Result`. Nested `defer { ...; defer ... }` runs inner `defer`s LIFO when the outer `defer` finishes |
| Registration & evaluation | Flow-sensitively armed when reached (early exits before `defer` skip it); evaluated lazily at exit (observing final `var` values) **after** any block/return/`?` result expression |
| Control flow, effects & implicit `@no(ctl, panic)` (`E0707`, `E0616`, `E0612`, `E0628`) | Forbids outer `return`/`?`/`recur(...)` (`E0707`), unhandled `@ctl` (`E0616`; locally handled `{ with @ctl ...; ... }` is allowed), and any operation or callee with implicit `@panic` (`E0628`, since `defer` carries implicit `@no(ctl, panic)`, statically preventing double-panic abort). Synchronous `@io`, `fn` ops, and `Ctl::unwind(k)` are charged at the `defer` site (`E0612`); invoking an open `@..` callback constrains it to `no_ctl` (`E0616`) |
| Provenance & LIFO checking (`E0549`, `E0535`, `E0532`, `E0604`, `E0527`, `E0625`) | Checked in reverse (LIFO) order at every exit edge. Does not lock sequential `ref`/`mut` uses in the body; `defer close(mut conn)` satisfies `E0527`. Once armed, the body and later `defer`s cannot freeze (`E0535`), escape (`E0604`), share via `^mut` (`E0510`/`E0604`), or reassign a `var mut` slot (`E0532`). Plain `defer body` always runs unconditionally at every scope exit (subsequent consumption of a linear binding consumed by `body` fails `E0549`). Guarded `defer(x) body` (tightly attached `(`) guards a single owned non-`var` unconsumed linear binding `x` (`E0625`/`E0549` otherwise): `body` must consume `x` on every normal exit path and must not consume any other outer linear binding (`E0625`). Consuming, destructuring, or returning `x` on a path statically disarms `defer(x)` at zero runtime cost (early exits such as `?` or panic unwind still run `body`); merging branches where `x` was consumed on only one branch fails `E0625` |
| Unwinding & `with` stacking | Shares one block LIFO stack with statement `with` (`with` above `defer` covers it). Runs once per reached registration on normal exit, `return`, `recur(...)` iteration tail jump (after evaluating next-iteration arguments and before binding the next state), `?`, panic unwinding, and `Ctl::unwind`. Because `defer` carries implicit `@no(ctl, panic)` (`E0628`), cleanup cannot trigger a double-panic abort |

```ebnf
DeferStatement ::= "defer" [ "(" ValueName ")" ] ( Block | Expression )
```

### Mandatory Inspection of Fallible Results and Must-Consume Linear Values

Every `!<T, E>` (`Result<T, E>`)—including `!<T, E>` parameters—must be inspected before normal scope exit (`E0720`):

```ril
use std/io

fn write_entry(line: str) @Io::Console -> !<(), str> {
    Io::println(line)
    Ok()
}
fn handle_log() @Io::Console -> !<(), str> {
    write_entry("propagated")?            -- OK: propagated via '?'
    match write_entry("matched") {        -- OK: handled via 'match'
        Ok()   -> ()
        Err(_) -> ()
    }
    let r = write_entry("tested")
    let _: bool = r == Ok()                     -- OK: reached comparison against 'Ok()' inspects Result
    let Ok() = write_entry("guarded") else { return Err("failed") }
    Ok()
}
```

```ril
-- Composite Results, collection exhaustion, and must-consume 'Ctl<...>' linear values (E0625):
eff Pause { fn yield_step() @ctl -> () }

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

fn safe_suspend(k: Ctl<fn() -> int>) @Pause -> int {
    defer Ctl::unwind(k)                  -- Armed 'defer' protects must-consume 'k' across unhandled 'ctl'
    Pause::yield_step()
    0
}

sub Resources {
    pub linear type(sub) nom File(.{ path: str, var written: int })
    pub fn open(p: str) -> new !<File, str> { Ok(File::(.{ path: p, var written: 0 })) }
    pub ref fn path(ref f: File) -> str { f._.path }
    pub mut fn write(mut f: File, n: int) -> () { f._.written = f._.written + n }
    pub fn close(f: File) -> int { let File::(.{ written, .. }) = f; written }
}

fn scoped_linear_demo() -> !<str, str> {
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
-- fn bad_drop_k(_k: Ctl<fn() -> int>) -> () {} -- Error [E0625]: unconsumed 'Ctl<...>' continuation
-- fn bad_ctl_k(k: Ctl<fn() -> int>) @Pause -> int { Pause::yield_step(); Ctl::resume(k) } -- Error [E0625]: live 'k' across unhandled 'ctl'
```

- **Satisfies `E0720`**: Matching `Ok(...)`/`Err(...)` on a reached path, comparing `==`/`!=` against `Ok(...)`/`Err(...)`, propagating (`?`), passing to an explicitly `!<T, E>`-typed parameter, or returning. Each `Result` in a composite or collection carries its own obligation (`?` and `recur(...)` jumps require all live `Result`s to be inspected or returned).
- **Must-consume linear values (`E0625`)**: Mode-free `Ctl<...>` continuations, user-defined `linear type` declarations, and any composite or nominal type transitively containing them (propagated across `sub`/`pkg` visibility boundaries and generic parameters):
  - **Explicit consumption (`E0625`, `E0549`)**: Every normal and early-exit (`return`/`?`) path must consume every live linear binding via direct root consumption (`Ctl::resume(k, ...)`, `Ctl::unwind(k)`, consuming call `File::close(f)`), return, container/function transfer, destructuring (`let Wrap::(x) = w` / `match`), or an armed consuming `defer`. Discarding, `_`, map overwrite, `clear`, or unconsumed collection elements fail `E0625`; double use, post-consume use, or returning a binding consumed by `defer` fail `E0549`.
  - **Generic linearity (`E0625`, `E0548`)**: Generic functions that drop, duplicate, conditionally skip, loop over, or suspend an unconstrained `T` across unhandled `ctl` forbid linear instantiations (`E0625`/`E0548`), while transparent generic identity (`fn id<T>(x: T) -> T { x }`) accepts linear types.
  - **Scoped-Access Linear**: User-defined linear types allow pinned `let`/`let mut` bindings, call-scoped `ref`/`mut` parameters (including value-backed `linear type(sub) Fd(int)`), and 1:1 `recur` state threading without consuming the binding; consuming or returning a linear value through call-scoped `ref`/`mut` access is rejected (`E0528`). `Ctl<...>` continuations remain strictly mode-free (`E0401`/`E0402`).
  - Across any unhandled `ctl` call, every live must-consume value must either be passed into that call or be managed by an armed consuming `defer` inside the same `ctl` boundary (`E0625`; a read-only `defer` does not arm).
  - Closures, named local `&up(...)` functions, top-level `let` bindings, and `meta` roots cannot capture or store must-consume linear values (`E0625` / `E0816`).

### Panic Recovery with `Panic::recover`

`Panic::recover` (in prelude `Core::Panic`) isolates synchronous panics behind a panic boundary expressed directly by its signature (`pub fn recover<T>(action: fn() @.. @no(ctl, io) &detach -> via T) @gc @no(panic) -> via(action) !<T, Report>`), unwinding active `defer` statements inside `action` before returning `Err(info)` where `info: Panic::Report` (`pub type(sub) Report(str)`, inspected via `Panic::message(report) -> str`):

```ril
fn parse_header(parts: []str) -> str {
    parts?[1] ?? panic("missing header value")
}

fn isolated_parse(parts: []str) -> !<str, Panic::Report> {
    Panic::recover \-> parse_header(parts)
}

fn test_recover_panic() -> () {
    let _: bool = isolated_parse(["k", "v"]) == Ok("v")
    let Err(info) = isolated_parse(["only_one"]) else { panic("expected panic") }
    let _: bool = len(Panic::message(info)) > 0
    let mut ext = [1, 2]
    Array::push(mut ext, 3)
    -- let _ = Panic::recover \-> Array::push(mut ext, 4) -- Error [E0534]: outer 'mut' violates '&detach'
}
test_recover_panic()
```

- **Panic boundary (`&detach`, `@.. @no(ctl, io)`)**: Expressed directly by `Panic::recover`'s callable parameter signature (`E0534`/`E0628`): `action` must not observe or mutate outer `var`/`mut`/`^mut`/`ref` state (`&detach`), capture outer `Ctl<...>` continuations (`E0625`), emit `@io` or `@ctl` (`@no(ctl, io)`), or invoke stateful outer `fn` handlers. Confined local state, local `with` handlers, stateless outer `fn` handlers, and zero-op non-`@ctl` capability effects (such as `@Sync`) are allowed and propagate to the enclosing scope.
- **Sealed `Panic::Report` (`E0301`, `E0308`, `E0810`)**: Direct construction fails `E0301`, representation access fails `E0308`, and `Panic::message(info)` is runtime-only (`E0810` in static evaluation).
- **Double panic**: Statically eliminated for user `defer` bodies by implicit `@no(ctl, panic)` (`E0628`).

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
let _: bool = describe(7) == "int:7" && describe(true) == "true"
```

| Evaluation context | Permitted calls (`E0810` otherwise) |
| :--- | :--- |
| Erased `type` evaluation (`type` functions, refinements, contracts) | `type` functions, `std/core` erased built-ins (`Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`) and `in(...)`, `meta fn` (with compile-time constant arguments in symbolic mode, `E0814`), confined closures, `Meta::*` introspection, and dual-phase core ops in ground mode (runtime `fn` prohibited, `E0810`) |
| Compile-time `meta` evaluation (`meta fn`, `meta let`, `meta[...]`, `meta expr`) | `meta fn`, pure static `type` functions (for compile-time constants/predicates; returning `type<T>` remains forbidden, `E0812`), confined closures, `Meta::*` introspection (`Meta::assert`, `Meta::compile_error`, reflection), and dual-phase core operations (`len`, `clone`, `derive`, `panic`, `String::repr`, plus pure `Array`/`Map`/`Set`/`String`/`Bytes`/`Int`/`Float`/`Math`) |
| Runtime (`fn`, closures) | Ordinary `fn`, closures, and runtime/dual-phase built-ins. Enters compile-time evaluation explicitly via `meta expr` / `meta { ... }` / `meta if` / `meta match` / `meta recur` (yielding immutable snapshots); cannot call erased `type` functions directly (`E0810`) and bridges to erased proofs solely via return types and `where ->` postconditions |

- **Explicit runtime-only `meta` expressions, `meta if`, `meta match`, and top-level `meta` statements (`E0301`, `E0810`, `E0814`, `E0816`, `E0520`, `E0707`)**:
  - `meta expr` / `meta { ... }`, `meta if`, `meta match`, and `meta recur` are permitted inside runtime functions/closures and at module/`sub` top level (`E0810` inside `meta fn`, `meta let`, `meta[...]`, `meta` expressions, or type functions, where code already runs at compile time). Calling a `meta fn` directly in runtime code outside a `meta` context or taking a first-class runtime reference to a `meta fn` fails `E0810`.
  - A module/`sub` top-level `meta` statement (`meta Meta::assert(...)`, `meta { ... }`, `meta if ...`, `meta match ...`, `meta recur ...`) wraps the full statement expression in compile-time evaluation and must evaluate to `()` or `never` (`E0301` on silently discarded non-unit values; use `meta let NAME = ...` to bind compile-time constants).
  - A runtime `meta` expression evaluates at compile time to a deeply immutable snapshot with `new` stripped (`E0520` on `let mut`; use `clone(...)` for a mutable copy), forbids escaping `type<T>`, callables, must-consume resources, or live-mode containers (`E0816`), and acts as a control-transfer barrier (`E0707`). Tight `meta[...]` is reserved exclusively for declaration/member attributes (`E0120` in expression position; write spaced `meta [...]` for a compile-time array literal).
  - Constant-argument `meta fn` calls fold automatically inside type bounds, refinements, and static proofs.
  - The operand of `meta expr`, the condition of `meta if`, and the scrutinee (plus arm guards) of `meta match` must be compile-time known (`E0814` on outer runtime locals or non-static values, `E0810` on runtime calls).
  - When statically concrete (e.g. over `Platform::OS` or a `meta let` constant), only the selected branch is checked; untaken branches are skipped.
  - Plain `if` / `match` in runtime code execute at runtime (`match` on `type<T>` in runtime code fails `E0816`; write `meta match <T>`).
- **Generic `meta match <T>`**: Checks each arm under its static type fact and resolves to the matching arm per concrete instantiation of `T`.
- **Nonnegative static bounds (`E0815`)**: Negative static sizes or counts where nonnegative static values are required fail `E0815`.

### Pure Type Functions and Result Restrictions

Ril's static layer runs pure, deterministic compile-time computation bounded by a step budget (`E0811`) with two roles:
- **Materialized compile-time values (`meta fn` / `meta let`)**: Produce deeply immutable runtime snapshots via `meta expr` / `meta if` / `meta match` (`E0812` forbids returning `type<T>`, `E0816` forbids escaping callables, linear resources, or erased symbols).
- **Erased `type` functions**: Return either `type<U>` (under symbolic arguments, runtime symbols cannot switch the underlying erased base type across `if`/`match`, `E0814`) or an erased scalar (`int`, `bool`, `str`, `bytes`), with zero runtime representation, built on the five irreducible `std/core` primitives (`Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`).

```ril
meta fn align_up(n: int, align: int = 4096) -> int {
    Meta::assert(n >= 0 && align > 0)
    ((n + align - 1) / align) * align
}
meta let PAGE = align_up(3000)
meta Meta::assert(PAGE == 4096)

type fn PaddedBuf<T, xs: []int> -> type {
    let a = Len<xs> + 1
    <[a]T>
}
```

```ril
-- Rejected compile-time functions, values, and budget overflows:
-- meta let _ = Meta::assert(PAGE == 0)         -- Error [E0830]: static assertion failed
-- meta let _ = panic("boom")             -- Error [E0831]: static evaluation panicked
-- meta fn bad_tv() -> type<int> { <int> } -- Error [E0812]: 'meta fn' cannot return 'type<T>'
-- meta fn bad_io() @io -> int { 1 }      -- Error [E0813]: 'meta fn' must be pure
-- fn rt_tv(t: type<int>) -> () {}        -- Error [E0816]: runtime parameter cannot hold 'type<int>'
-- type fn Spin<T> -> type { <Spin<T>> }
-- type Boom = Spin<int>                  -- Error [E0811]: compile-time evaluation budget exceeded
```

- **Pure Static Domain (`E0335`, `E0813`)**: `TypeFnDecl`, `meta fn`, and `meta let` permit local `var`/`let mut`, confined closures, `recur` loops, and recursion in ground mode, while forbidding `@Eff` / `&State` annotations (`E0335` on type functions, `E0813` on `meta fn`).
- **Static Value & Storage Boundaries (`E0812`, `E0816`)**: `meta fn` returns and `meta[...]` attributes cannot expose `type<T>` (`E0812`). `meta fn` returns, `meta let` constants, and `meta[...]` attributes cannot export callables, `Ctl<...>` continuations, erased symbols, or must-consume resources, and runtime values, parameters, storage, and closures cannot hold `type<T>` (and bare `type` is permitted only inside `type fn` signatures/returns and `type fn(...) -> ...`, `E0816`). `ctl` declarations, `ctl` operations, `ctl` handlers, `Ctl::resume`, and `Ctl::unwind` are prohibited in `TypeEval` and `MetaValue` (`E0810`).
- **Compiler Root Evaluation & Monomorphization Budget (`E0811`)**: Every compile-time root (`type fn` application, refinement check, `meta let`, top-level `meta` statement, `meta[...]`, static value argument, compile-time `meta fn` call) runs under a deterministic step budget (1 unit per call entry and `recur` jump), and polymorphic-recursion monomorphization runs under a deterministic depth and type-size guard.
  - Exhausting either budget hard-aborts compilation with uncatchable `E0811` (never folding to `false`/`unsat`; partial type previews in diagnostics are informational only).
- **Static Defects (`E0830`, `E0831`)**: Failed `Meta::assert` hard-aborts compilation with `E0830`; static `panic` or arithmetic defects hard-abort compilation with `E0831`.

```ebnf
MetaLetDecl ::= [ Visibility ] "meta" "let" ( ScreamingSnakeCase | Wildcard ) [ ":" TypeExpression ] "=" Expression
MetaFnDecl  ::= { MetaAttr } [ Visibility ] "meta" [ FnWriteMode ] "fn" ValueName [ GenericParams ]
                "(" [ ParameterList ] ")" ReturnSpec [ [ SignatureWhereClause ] Block ]
```

### Static Refinements, Termination, and Static Proof Guarantees

`StaticProof` (`|> RefinementPred`) and first-class refinement, range, sized-array, and literal-union types attach zero-cost compile-time verification obligations backed by erased `type` functions (returning `bool`), integer/`f64` ranges, and parenthesized static boolean expressions `(expr)` (`true` accepts, `false` rejects with `E0323`; non-`bool` fails `E0306`). Verification metadata is erased at runtime and applies in type expressions, record fields, generic parameters, function/callable parameters, named return specs, immutable `let` bindings (`let x |> NonZero = 5`), `recur` loop state annotations and invariants, and non-linear nominal invariants (`type nom Port(1..=65535)` and `sub`-sealed mutable Pack/Unpack invariants).

```ril
pub type Span = .{ lo: int, hi: int }
pub type fn NonEmptySpan<s: Span> -> bool { s.lo < s.hi }
pub type fn Below<x: int, hi: int> -> bool { 0 <= x && x < hi }
pub type fn MinLen<xs: []int, n: int> -> bool { Len<xs> >= n }

pub fn make_span(lo |> Below<hi>, hi: Positive) -> Span |> NonEmptySpan {
    Span.{ lo, hi }
}

pub fn build_range(n: Nat) -> new [n]int {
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

-- Automatic size-change termination (SCT) and explicit `where recur(...)` clear '@diverge':
pub fn countdown(n: Nat) -> int {
    if n == 0 { 0 } else { countdown(n - 1) }
}
pub fn ack(m: Nat, n: Nat) -> Nat
where
    recur(m, n)
{
    match {
        m == 0 -> n + 1
        n == 0 -> ack(m - 1, 1)
        _ -> ack(m - 1, ack(m, n - 1))
    }
}

fn test_proofs() -> () {
    let lo: Nat = 2
    let hi: Positive = 5
    let span = make_span(lo, hi)
    let xs = build_range(3)
    let _: bool = span.hi - span.lo == 3 && xs[2] == 2 && countdown(3) == 0
}
test_proofs()
```

```ril
-- Rejected static proof and refinement forms:
-- fn bad_colon(n: NonZero) -> int { n }                           -- Error [E0306]: unapplied predicate 'NonZero' is not a Type; write 'n |> NonZero'
-- fn bad_ret() -> NonZero { 1 }                                   -- Error [E0306]: write '-> int |> NonZero'
-- fn bad_let() -> int { let n |> Nat = -1; n }                    -- Error [E0323]: fails refinement '0..'
-- fn bad_var() -> int { var n |> NonZero = 5; n = 6; n }          -- Error [E0120]: 'let |> Pred' requires immutable 'let'
-- fn bad_untyped(x) -> int { x }                                  -- Error [E0544]: missing parameter type or leading proof
```

- **Kind discipline (`E0306`)**: First-class range types (`0..=32`, `0..n`) and pure range aliases (`Nat`, `Positive`, `U8`–`U64`, `I8`–`I64`) have kind `type` and appear directly after `:` and `->` (`x: U32`, `addr: U64 |> Aligned`, `-> 0..=32`, `-> Positive`, `[Nat]Nat`, `?Nat`). Non-range refinement aliases (`type EvenInt = int |> Even`) and unapplied `bool`-returning `type` functions (`NonZero`, `Between`, `InBounds`) must be introduced via `|>` (`E0306` after `:` or in bare `type` position).
- **Base-type omission (`E0344`, `E0534`)**: Whenever a leading `|> Pred` uniquely determines a concrete non-domain subject type, the base type may be omitted on generic value parameters (`<cap |> Positive>`), record fields, `type`-function parameters, function/`eff`/callable/closure parameters (`x |> NonZero`, `k |> in(m)`), immutable `let` bindings, and `recur` state annotations. Return types always begin with an explicit type (`-> U32`, `-> 0..=32`, `-> int |> NonZero`, `-> Span |> NonEmptySpan`); generic/domain subjects (`NonEmpty`, `SameLen`) and wrapped returns (`?T`, `!<T, E>`) require an explicit base type (`E0344` on signatures; `let xs |> NonEmpty = [1]` infers from RHS).
- **Five irreducible erased primitives (`E0810`)**: `std/core` defines five irreducible erased built-in type functions — `Len<xs>`, `Pre<x>`, `pkg KeyIn<key, c>` (exposed via the keyword `in(k, c)` / `k |> in(c)`), `IsTag<x, tag>`, and `All<xs, P>` — atop which standard prelude refinement aliases (`Nat`, `Positive`, `U8`, `UnicodeScalar`, `NonZero`, `Between`, `InBounds`, `Finite`, `NonNaN`, `IsSome`, `IsOk`, etc. in `std/core.ril`) are self-hosted. Calling erased `type` functions at runtime fails `E0810`.
- **Ground vs. symbolic static evaluation (`E0313`, `E0810`, `E0811`, `E0814`)**:
  - *Ground mode* (all-constant arguments): evaluates concretely under the step budget (`E0811`/`E0830`/`E0831` hard-abort compilation, never folding to `false`/`unsat`).
  - *Symbolic mode* (runtime symbols or `0`-quantity indices): executes in the acyclic total fragment (`E0313` recursion cycles, `E0810` `panic`/`assert`, `E0361` `/`/`%`/`<<`/`>>`, `E0814` non-constant `meta fn` args or runtime-symbol base-type branching). Static `<...>` arguments accept pure static expressions (parenthesize `>`/`>=`/`>>`).
- **Nominal & mapped sum construction in `type fn` (`-> [linear] type[(sub|pkg)] nom | sum`, `E0308`, `E0318`, `E0625`)**:
  - `type fn Name<Params...> -> [linear] type[(sub|pkg)] nom { <RepType> }` defines a generative nominal type constructor whose representation type is computed by the body (including dependent refinements such as `type fn Matrix<r: Positive, c: Positive> -> type nom { let total = r * c; <[total]f64> }`), wrapped with `Name<...>::(...)` and unwrapped with `._` under the declared `sub`/`pkg` visibility and optional `linear` discipline.
  - `type fn Name<Params...> -> [linear] type[(sub|pkg)] sum { <sum { ... }> }` defines a generative algebraic sum type constructor whose variants come from static `<sum { ... }>` literals (combining static cases, spreads, and mapped comprehensions `in(expr) as pat -> ("Tag")(Payload)`). `<sum { ... }>` is permitted solely as the return of a `type fn ... -> type sum` (`E0318` elsewhere), and `->` GADT result annotations are prohibited inside `<sum { ... }>` (`E0120`).
- **Guaranteed static proof domain (`E0323`, `E0361`, `E0362`)**: Leading generic type parameters of a predicate `type` function deduce automatically from the subject and arguments (`i |> InBounds<xs>`, `k |> in(m)`, `-> new []U |> SameLen<xs>`). Ril guarantees deterministic static verification across the following semantic fragment:

  | Proof domain | Statically verified properties |
  | :--- | :--- |
  | Equality, containers & cardinality | Congruence over immutable paths and fields; array read-over-write (`Select`/`Store`/`Swap`); distinct-key `Map`/`Set` cardinality bounds (`Len<c> >= k`) |
  | Integer arithmetic & bitwise | Difference bounds and linear integer arithmetic over values, fields, and `Len<...>`; disequalities (`a != b`) and disjunctive clauses (`\|\|`); exact truncating `/` and `%`; arithmetic shifts `<<`/`>>` and bitwise known-bits (`&`, `\|`, `^`, `~`, power-of-two checks) |
  | Product strides & container elements | Multi-dimensional stride bounds ($2 \le k \le 4$ factors); universally quantified container invariants (`All<xs, P>`, refined array elements preserved across indexing, `push`, `xs[i] = v`, and permutations `swap`/`reverse`/`sort`/`sort_by`); sum variant tags (`IsTag` / `!IsTag`) |
  | IEEE-754 `f32` / `f64` | Width-aware strict classification, interval, and transitive ordering over `Float = f32 \| f64` (`NonNaN`, `Finite`, `IffFinite`, `IffNaN`, `NonZeroF`, `PositiveF`, `NonNegF`, `BetweenF`, `UnitInterval`, `f32`/`f64` ranges, outward-rounded integer conversions, and `+0.0 == -0.0` soundness) |

- **Termination (`where recur(...)` & automatic termination checking, `E0323`, `E0709`, `E0120`)**:
  - Both `recur` loops (excluding `recur in`) and named functions accept `where recur(e1, e2, ...)` (with tight `(`) lexicographic non-negative integer termination measures (`E0323` on failure; `where -> recur(...)`, empty `where recur()`, or `where recur(...)` on `eff` operations / `recur in` fails `E0120`).
  - Direct and mutual recursion over bounded integer counters, collection lengths, range widths, and acyclic deeply immutable strictly positive algebraic substructures are automatically proved terminating (clearing implicit `@diverge`; sealed representations and mutable/shared cyclic graphs are never assumed acyclic). Runtime recursive call cycles still retain call-stack `@abort`.
- **Callable contracts, invariants & `derive` (`E0323`, `E0363`, `E0534`, `E0552`, `E0910`)**:
  - `CallableType` values, closures, function tables, and `Ctl<...>` continuations carry contravariant preconditions and covariant postconditions matched under positional α-equivalence (`E0534` on incompatibility).
  - Accessible nominal invariant types (including `sub`-sealed mutable Pack/Unpack invariants) and Sigma dependent records support `derive` blocks re-verified at normal block exit (`E0323`; mid-block draft coercion fails `E0536`).
  - Persistent dependent types require `Stable` paths (`E0363`), erased `0`-quantity indices cannot evaluate at runtime (`E0817`), public signatures cannot leak private `type` predicates (`E0910`), and compiled module interfaces enforce variance compatibility on erased shapes and contracts (`E0552`).
- **Immutable `let` proofs (`E0120`, `E0323`)**: `let x |> Pred = expr` and `let x: T |> Pred = expr` verify `Pred` on `expr` and seed the proved facts into the enclosing block. Trailing `|>` guards on `var`, `let mut`, `let ^mut`, `let ref`, and `let via` bindings are prohibited (`E0120`).
- **Parameter type omission & `meta` callables (`E0544`, `E0344`, `E0810`)**: A `RegularParam`, `MetaParam`, `CallableType` parameter, `StaticValueParamDecl`, `TypeFnParam`, or `ReturnSpec` with a leading `StaticProof` / `PipelineConstraint` may omit its explicit type (`E0544` if neither type nor proof is written; `E0344` if the leading proof does not uniquely determine a concrete type). Callables declaring `MetaParam`s require compile-time static arguments at direct call sites (`E0814`) and cannot decay to runtime `CallableType` values (`E0810`).

### Static Type Values and Type Quotation

`type<T>` is the exact static type of a compile-time **type value** representing type `T`. `<T>` quotes `T` into a static type value, and any `type<T>` binding `tv` can be referenced directly in type position:

```ril
type fn Nullable<T = int> -> type { <?T> }
type fn Unpack<T> -> type {
    let tv: type<T> = <T>
    <.{ item: tv }>
}
type OptInt = Nullable<>
meta Meta::assert(<OptInt> == <?int> && <?int> == <Option<int>> && <!<int, str>> == <Result<int, str>>)
meta Meta::assert(<int> != <f64>)
-- let bad_bare = int                  -- Error [E0319]: bare type in value expression; write '<int>'
```

- **Quotation boundary (`E0319`, `E0816`)**: Bare `type` is permitted only in `type fn` signatures/returns and `type fn(...) -> ...` types (`E0816` in runtime/`meta fn` storage); bare type names in value expressions (`let x = int`) fail `E0319` (unit constructors such as `None`/`Disconnected` and payload sum constructors such as `Ok` are values).
- **Type-function parameters & defaults (`E0316`, `E0320`, `E0544`)**: Trailing defaults are supported (`E0316` if non-trailing; `E0320` on self/forward references). A `ValueName` `TypeFnParam` omitting `: TypeExpression` requires a `|>` constraint (`E0544` otherwise).

```ebnf
TypeValueType    ::= "type" [ "<" TypeExpression ">" ]
TypeFnParam      ::= PascalCase [ TypeConstraint ] [ "=" TypeExpression ]
                   | ValueName [ ":" TypeExpression ] { "|>" PipelineConstraint } [ "=" Expression ]
                   | ModeParamDecl
```

### Structural Type Pattern Matching

```ril
type nom UserId(int)
type sum Shape { Circle(f64); Rect(f64, f64); Origin }
type fn UnwrapAny<T> -> type {
    match <T> {
        <!<let OkT, _>>              -> <OkT>
        <?let Inner>                 -> <Inner>
        <_::(let Inner)>             -> <Inner>    -- Matches accessible nominal wrappers
        <_::{ Circle(let R), .. }>   -> <R>        -- Matches accessible sums containing a 'Circle(R)' variant
        <fn(..) @& -> let R>         -> <R>        -- Extracts return type of any fn regardless of params/effects/state
        <.{ id: int, ..let R }>      -> <R>        -- Captures remaining structural record tail
        _                            -> <T>
    }
}
meta Meta::assert(<UnwrapAny<!<int, str>>> == <int> && <UnwrapAny<Result<int, str>>> == <int>)
meta Meta::assert(<UnwrapAny<?str>> == <str> && <UnwrapAny<UserId>> == <int>)
meta Meta::assert(<UnwrapAny<Shape>> == <f64>)
meta Meta::assert(<UnwrapAny<fn(int) @io -> bool>> == <bool>)
meta Meta::assert(<UnwrapAny<.{ id: int, name: str }>> == <.{ name: str }>)

-- State-indexed nominal payload refined via type pattern matching:
type nom Disconnected
type nom Connected
type ConnState = Disconnected | Connected
type fn FdFor<S: ConnState> -> type {
    match <S> {
        <Disconnected> -> <-1>
        <Connected>    -> <Nat>
    }
}
linear type(sub) nom Conn<State: ConnState>(.{ fd: FdFor<State> })
fn open_conn() -> Conn<Disconnected> { Conn::(.{ fd: -1 }) }
fn dial_conn(c: Conn<Disconnected>, fd: Nat) -> Conn<Connected> {
    let Conn::(_) = c
    Conn::(.{ fd })
}
ref fn read_fd(ref c: Conn<Connected>) -> Nat { c.fd }
fn close_conn(c: Conn<Connected>) -> () { let Conn::(_) = c }
fn demo_conn() -> int {
    let c0 = open_conn()
    let c1 = dial_conn(c0, 3)
    let fd = read_fd(ref c1)
    close_conn(c1)
    fd
}
let _: bool = demo_conn() == 3
```

- **Type-pattern binders & wildcards**: `let U` binds an exact type variable (or `Slot`/`Access` in `let S let A field: ...` / `let A field: ...`; `let _` ignores the mode when paired with a non-`_` type). In array (`<[]_>`), map value (`<[let K: _]>`, `<[_: _]>`), and record field (`<.{ id: _ }>`) type patterns, bare `_` wildcards both storage mode and type. `<(..)>` matches nonempty tuples (distinct from `()`). Bare `PascalCase` heads match concrete nominal or sum constructors (`E0306` on type-constructor pattern variables).
- **Callable type patterns**: `<fn(..) [CallableAnnot] -> let R>` matches callable types structurally using `CallableType` parameter-mode, effect, and state annotations (`(..)` matches any parameter list; omitted parameter mode matches plain mode only, explicit `ref`/`mut`/`^mut`/`new` match that exact mode, and `via` matches any parameter mode; omitted `@`/`&` matches pure empty sets; `@..` / `&..` / `@&` match open sets; `@no(...)` exclusions constrain allowed effects/behaviors; explicit `@Eff` and `&up` / `&up(ref)` / `&up(mut)` / `&up(^mut)` / `&no(up)` / `&detach` / `&detach(mut)` require matching clauses; named `&up(x)` fails `E0538`). Continuation handles match via nominal pattern `<Ctl<let F>>` (or `<Ctl<fn(..) -> let R>>`).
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
TypeCallablePattern   ::= "fn" "(" [ ".." | TypeCallableParam { "," TypeCallableParam } [ "," ] ] ")" [ CallableAnnot ] "->" [ "new" | "ref" | "^mut" ] TypePatternInner
TypeFnPattern         ::= "type" "fn" "(" [ ".." | TypePatternInner { "," TypePatternInner } [ "," ] ] ")" "->" TypePatternInner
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

type fn Select<T: .{ .. }, keys: []str> -> type {
    let chosen = select_fields(Meta::fields(<T>), keys)
    <.{ in(chosen) as f -> f.slot f.access (f.key): T.[f.key] }>
}

type Model = .{ id: int, var title: str, mut rows: []int }
type Patch = Select<Model, ["title", "rows"]> -- .{ var title: str, mut rows: []int }
type nom Args(.{ query: str, limit: int = 10 })
meta Meta::assert(Meta::has_default(<Args>, "limit") && !Meta::has_default(<Args>, "query"))
meta Meta::assert(Meta::default_value(<Args>, "limit") == Some(10) && Meta::default_value(<Args>, "query") == None)
meta Meta::assert(Meta::field_keys(<Args>) == ["limit", "query"] && Meta::tuple_arity(<(int, str)>) == 2)

fn read_field<T: .{ .. }>(via rec: T, meta key: str |> Meta::KeyOf<T>) -> via(rec) T.[key] {
    rec.[key]
}
fn test_introspection() -> () {
    let m = Model.{ id: 9, var title: "init", mut rows: [1] }
    let _: bool = read_field(m, "title") == "init"
}
test_introspection()
```

```ril
type nom Doc(str)
meta[Doc::("model")]
type nom Args(.{
    meta[Doc::("query")]
    query: str,
    limit: int = 10,
})
type sum Color { Red; Green; Blue }

meta Meta::assert(Meta::type_kind(<Args>) == Meta::TypeKind::Nominal && Meta::type_kind(<int>) == Meta::TypeKind::Primitive)
meta Meta::assert(Meta::sum_tags(<Color>) == ["Blue", "Green", "Red"])
meta Meta::assert(len(Meta::attributes(<Args>, <Doc>)) == 1)
meta Meta::assert(len(Meta::attributes(<Args.query>, <Doc>)) == 1)

-- Rejected introspection and mapped-record forms:
-- meta let _ = Meta::fields(<int>)   -- Error [E0301]: type rejected by static check
-- type BadMap = .{ in([1, 2]) as k -> (k): int } -- Error [E0341]: mapped record key must evaluate to 'str'
-- type BadKey = .{ in(["fn"]) as k -> (k): int } -- Error [E0815]: keyword 'fn' is not a valid FieldLabel
-- type BadIdx = (int, str).[-1]         -- Error [E0815]: negative static tuple index '-1'
```

- **Constituent & raw projection (`T.[k]`, `T._`)**: Projects field type `T.field` / `T.["field"]` on accessible records (requiring visibility of only the wrapper and the accessed field), `T.0` / `T.[0]` on tuples, payload type `T.Variant` / `T.["Variant"]` on accessible sums (`()` for unit variants), and unwrapped payload type `T._` on fully accessible nominal wrappers (`()` for unit nominals; `E0308` when sealed).
- **`Meta::Slot`, `Meta::Access`, `Meta::Field`, `Meta::TypeKind`, predicates, and structure queries**:
  - `Meta::Slot` (`Let`, `Var`) and `Meta::Access` (`Immutable`, `Ref`, `Mut`, `SharedMut`) live in the `Meta` namespace (not re-exported top-level in the prelude). `Meta::Field` is the record alias `.{ key: str, slot: Slot, access: Access, has_default: bool }`.
  - Universal scope-invariant compile-time predicates query intrinsic type properties: `Meta::type_kind(<T>) -> Meta::TypeKind` (12 variants: `Primitive`, `Unit`, `Never`, `Record`, `Tuple`, `Array`, `Map`, `Set`, `Sum`, `Nominal`, `Fn`, `Meta`), `Meta::is_writable(<T>) -> bool` (`Meta::Writable`), `Meta::is_composite(<T>) -> bool` (`Meta::Composite`), `Meta::is_linear(<T>) -> bool` (`Meta::Linear`), `Meta::is_flat(<T>) -> bool` (alongside `Meta::Flat`, `Meta::size_of`, and `Meta::align_of` for flat zero-GC types), and `Meta::is_portable(<T>) -> bool` (backing the cross-thread `Meta::Portable` refinement predicate).
  - Record, tuple, and sum introspection are strictly separated and target-constrained (`Meta::Record`, `Meta::NominalRecord`, `Meta::Tuple`, `Meta::NonEmptyTuple`, `Meta::Sum`, `Meta::Declared`, `Meta::SumTagOf`):
    - `Meta::field_keys<T |> Meta::Record>(<T>) -> []str` returns field keys in UTF-8 byte order; `Meta::fields<T |> Meta::Record>(<T>) -> []Meta::Field` returns full field descriptors (requiring full record accessibility, `E0308` if any field is sealed).
    - `Meta::tuple_arity<T |> Meta::Tuple>(<T>) -> int` returns tuple arity (`0` for `()`).
    - `Meta::sum_tags<T |> Meta::Sum>(<T>) -> []str` (pure-Ril self-hosted over `Meta::sum_cases`) lists deduplicated case tags in UTF-8 byte order; `Meta::sum_cases<T |> Meta::Sum>(<T>) -> []Meta::SumCase` returns `.{ tag: str, arity: int }` descriptors (`E0301` non-sum; `E0308` sealed sum; for type-indexed GADT sums, returns only statically reachable variants and defers on unresolved type arguments).
- **Mapped records, tuples & sums**:
  - Record types (`.{ in(expr) as pat -> [ModeModifier] (key): type }`) and value-level mapped record literals (`.{ in(expr) as pat -> [ModeModifier] (key): expr }` / `Alias.{ in(expr) as pat -> [ModeModifier] (key): expr }`) iterate static collections or ranges and evaluate `(key)` in the scope of `pat` (requiring `str` `E0341`, valid non-keyword `FieldLabel` `E0815`, and no duplicates `E0210`).
  - Mapped tuple types (`(in(expr) as pat -> type)`) and values (`(in(expr) as pat -> expr)`) iterate static collections or ranges to synthesize nonempty tuples (`E0312` on single-element tuples; empty comprehension yields `()`; tuple elements have immutable slots, `E0356` on storage modifiers).
  - Mapped sum types (`<sum { in(expr) as pat -> (tag)[(Payload...)] }>`, returned from `type fn ... -> [linear] type[(sub|pkg)] sum`) iterate static collections or ranges and evaluate `(tag)` as a `PascalCase` variant name (`E0341` non-`str`, `E0815` invalid tag identifier, `E0210` duplicate tag; `E0318` outside `type fn ... -> type sum`).
- **Generic inverse nominal wrapping, dynamic member reflection & exhaustive sum dispatch (`T::(raw)`, `::[expr]`, `meta recur`)**:
  - Inside a `meta match <T>` arm matching `<_::(let Inner)>`, `T::(raw)` constructs the generic nominal wrapper from an `Inner` value (enforcing `E0308` on sealed types and `E0323` on unverified nominal invariants per concrete instantiation).
  - `S::[tag](args)` constructs or pattern-matches a sum case dynamically from a compile-time `str` tag (`E0301` non-sum, `E0336` unknown case).
  - Exhaustive generic sum dispatch composes `match` with `meta recur in(Meta::sum_cases(<T>)) as c { T::[c.tag](payload) -> ... }` (using `meta if c.arity == 0 { T::[c.tag] -> ... } else { T::[c.tag](payload) -> ... }`), specializing each case statically with full access to outer `mut` captures, `return`, and linear sum consumption (`E0625`).
  - `Namespace::[name]` / `Namespace::[name](args)` resolves a member statically on a `sub` or module namespace by compile-time `str` name (`E0201` private, `E0202` missing).
- **Metadata, defaults, resource embedding & declaration reflection (`Meta`)**: `Meta::attributes(target, <A>)` (accepting quoted `<T>`, `<T.field>`, `<T.[key]>`, `<Sum::Variant>`, `<Sum::[tag]>`, `<fn>`, `<@Eff>`, `<Eff::op>`, `<Eff::["op"]>`, `<Sub>`, or `<Sub::["fn"]>`), `Meta::operations(<@Eff>)`, `Meta::functions(<Sub>)`, self-hosted `Meta::has_default<T |> Meta::NominalRecord>(<T>, key)`, `Meta::default_value<T |> Meta::NominalRecord>(<T>, key) -> ?T.[key]`, and `Meta::embed_text(path)` / `Meta::embed_bytes(path)`.

```ebnf
MappedRecordType          ::= ".{" MappedComprehensionClause "->" [ ModeModifier ] "(" Expression ")" ":" TypeExpression "}"
MappedRecordExpr          ::= [ TypeReference ] ".{" MappedComprehensionClause "->" [ ModeModifier ] "(" Expression ")" ":" Expression "}"
MappedTupleType           ::= "(" MappedComprehensionClause "->" TypeExpression ")"
MappedTupleExpr           ::= "(" MappedComprehensionClause "->" Expression ")"
SumLiteralType            ::= "sum" "{" [ SumLiteralItem { Separator SumLiteralItem } [ Separator ] ] "}"
SumLiteralItem            ::= MappedComprehensionClause "->" "(" Expression ")" [ "(" [ VariantPayloadType ] ")" ]
                            | VariantSpread
                            | VariantDecl
MappedComprehensionClause ::= "in" "(" ( RangeExpr | Expression ) ")" "as" Pattern
ModeModifier              ::= RecordFieldMode | MappedModeExpr [ MappedModeExpr ] | "var" MappedModeExpr | MappedModeExpr ( "mut" | "^mut" | "ref" )
MappedModeExpr            ::= QualifiedName { "." ( FieldLabel | Wildcard ) }
DynamicMemberExpr         ::= QualifiedName "::" "[" Expression "]" [ "(" [ ArgumentList ] ")" ]
```

### Declaration Metadata Attributes

Compile-time `meta[expr1, expr2]` attributes (with tight `[`) attach deeply immutable constant values (`E0814` on non-static expressions; `E0812`/`E0816` on type values or callables).
- Permitted on nominal wrapper/marker types, sums, `sub` declarations, nominal root record fields, sum cases, effects, effect operations, and functions (`E0708` on transparent aliases, structural record fields, `use` imports, `ffi` blocks, `defer` / `with` statements, or local `let`/`var`).
- **Typed attribute constraints (`Meta::AttributeSpec`)**: Annotating an attribute type declaration with `meta[Meta::AttributeSpec::(.{ targets: [Meta::AttributeTarget::...], unique: true })]` (`Meta::AttributeTarget` variants: `TypeDecl`, `Field`, `SumCase`, `Fn`, `Effect`, `EffectOp`, `Sub`) validates allowed attachment targets and uniqueness at every declaration site (`E0708`).

```ril
pub type nom Route(str)
pub type nom Role(str)

meta[Route::("/users"), Role::("admin")]
pub type nom CreateUserReq(.{
    meta[Role::("pii")]
    email: str,
})
-- meta[Route::("/x")] type BadAlias = int              -- Error [E0708]: 'meta[...]' prohibited on transparent alias
-- type BadFieldMeta = .{ meta[Role::("pii")] id: int } -- Error [E0708]: structural record field forbids 'meta[...]'
```

```ebnf
MetaAttr    ::= "meta" "[" MetaArgList "]"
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
    pub type(sub) nom Rad(f64)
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
  - **Scope isolation**: Only the prelude is automatically in scope; `Super::` accesses enclosing file/`sub` items (including parent-private items; `E0208` at file root), while downward or sibling access requires `pub` or same-package `pkg` (`E0201`).
  - **Representation visibility boundary**: `sub`-sealed payloads, fields, and sums stay transparent within their defining file or `sub` and its descendant `sub`s (`E0308` outside); `pkg`-sealed representations stay transparent across the defining package and sealed outside (`E0308`).
- **Top-Level Purity (`E0202`, `E0906`, `E0205`)**: File and `sub` top-level allow only pure deeply immutable `ValueName` `let` constants and `ScreamingSnakeCase` `meta let` constants (needing zero `&up` when read; `ScreamingSnakeCase` is exclusive to `meta let`, `E0101`).
  - Mutable, shared, or live `ref` top-level bindings (`var`, `let mut`, `let ^mut`, `let ref`) fail `E0906`; impure initializers fail `E0202`; top-level `?` fails `E0205`.

```ebnf
SourceFile     ::= ModuleFile
ModuleFile     ::= { ModuleHeader Separator } { ModuleItem Separator } [ ModuleItem ] EOF
ModuleHeader   ::= "@" ForbidClause { "@" ForbidClause }
ModuleItem     ::= UseDecl | ForeignUseDecl | SubDecl | FunctionDecl | MetaFnDecl | MetaLetDecl
                 | MetaExprStmt | LetDecl | TypeDecl | TypeFnDecl | NominalTypeDecl
                 | SumTypeDecl | EffectDecl | EffectAliasDecl
MetaExprStmt   ::= "meta" Expression
ForeignUseDecl ::= [ Visibility ] "ffi" "(" TargetPath [ ":" StringLiteral ] ")" PascalCase "{" { ForeignFnItem Separator } [ ForeignFnItem ] "}"
TargetPath     ::= SnakeCase { "/" SnakeCase }
ForeignFnItem  ::= { MetaAttr } [ FnWriteMode ] "fn" ValueName "(" [ ParameterList ] ")" ReturnSpec
                 [ SignatureWhereClause ]
SubDecl        ::= { MetaAttr } [ Visibility ] "sub" PascalCase "{" { ModuleHeader Separator } { SubItem Separator } [ SubItem ] "}"
SubItem        ::= ModuleItem
Visibility     ::= "pub" | "pkg"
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

- **Package roots (`E0208`, `E0209`)**: `pkg/...` resolves inside the current package, `std/...` resolves standard-library modules, and `<dep>/...` resolves mounted dependencies. Mount names `pkg` and `std` are reserved; missing modules or single-segment paths fail `E0208`; absent members fail `E0209`.
- **Directory entry folding (`E0203`, `E0208`)**:
  - A subdirectory file matching its parent directory name (`<root>/.../<dir>/<dir>.ril`, with at least one directory under `<root>`, so `pkg/pkg.ril` stays `pkg/pkg`) is that directory's canonical entry module `<root>/.../<dir>` (e.g. `use pkg/parser` resolves `pkg/parser/parser.ril` and binds `Parser`).
  - Folding applies at most once (`pkg/a/a/a.ril` maps to `pkg/a/a`); importing the unfolded path `use pkg/parser/parser` fails `E0208`; coexisting `<dir>.ril` and `<dir>/<dir>.ril` fail `E0203`.
- **Acyclicity & self-imports (`E0204`, `E0208`)**:
  - Modules and inline `sub`s cannot import themselves (including `sub` importing its enclosing file by path or referencing its own module binding indirectly via the Prelude).
  - Cross-package dependency cycles and cross-directory intra-package cycles fail `E0208`. Modules in the same physical directory (including `<dir>/<dir>.ril` and its siblings) may import each other cyclically, and mutually recursive declarations within a file are allowed.
  - Standard-library modules form a strict acyclic DAG (`std/core` -> core collection/meta modules -> remaining `std/*` -> `std/prelude`) with no implicit Prelude injection.
- **Default module binding (`E0102`, `E0203`)**: Unaliased `use pkg/http_server` binds `HttpServer` (`to_pascal_case`), rejecting invalid acronym casings (`a_b` -> `AB`) and digit-leading segments (`sha_256`; write `sha256.ril` -> `Sha256`) with `E0102`, and rejecting `super.ril` with `E0203`.
- **Visibility hierarchy & local imports (`E0201`)**: `private(scope) < pkg < pub`. Private items are visible to their defining scope and descendant `sub`s via `Super::`; direct downward reachability along an inline `sub` path is capped by every enclosing `sub`, and `pub use` cannot widen target visibility (including `pub use PrivateSum::Variant` or re-exporting a private `sub` itself), while a same-file facade may `pub use` `pub` items defined inside a private inline `sub` without exposing the `sub` itself. Private `use` declarations may also appear inside function/expression blocks (e.g. `use Shape::(Circle, Rect)` or `use Shape::Circle as C`).
- **Interface consistency (`E0910`)**: Every type, transparent field/variant, `TypeFunctionExpr` body, parameter/field default, and unhandled `@Eff` in a declaration must be accessible from every scope that can reach that declaration (`sub`-sealed representations stay file/`sub`-private; `pkg`-sealed representations must be at least `pkg`-accessible).
- **Compile-time resource embedding (`Meta::embed_text(path)` / `Meta::embed_bytes(path)`)**: Embeds a static asset file at compile time as a `str` or `bytes` constant (e.g. `meta let DATA = Meta::embed_text("assets/data.txt")`).
  - Default expression type is `str` or `bytes`, with exact `Len` statically known; `Meta::embed_text` validates UTF-8 (`E0815`) and normalizes `\r\n` to `\n`, while `Meta::embed_bytes` preserves raw bytes verbatim.
  - **Security & quotas (`E0208`)**: Paths must be relative, slash-separated, symlink-safe, case-matched, and inside the package's `[resources] roots` allowlist (default `["assets"]`; `ril.toml`, `.git`, `.env*`, `*.ril`, `*.rili`, `*.pem`, `*.key`, `id_rsa`, `id_ed25519` are unconditionally denied). Per-file limit is 4 MiB and per-package total is 32 MiB.

```ebnf
UseDecl     ::= [ Visibility ] "use" FilePath [ "as" PascalCase ]
              | [ Visibility ] "use" ModulePath "::" ( "(" ImportList ")" | "*" | ImportItem )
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

fn main() @io -> !<(), str> {
    with Fs::read_host()
    let raw = Result::map_error(Fs::read_text("config.json"), Fs::message)?
    if raw == "" { Err("empty config") } else { Ok() }
}
-- Missing 'fn main' in executable root       -- Error [E0903]
-- fn main(argc: int) -> int { argc }         -- Error [E0904]: invalid 'main' signature
-- sub Sub { fn main() -> () {} }             -- Error [E0904]: 'main' prohibited inside 'sub'
-- pub let root_export = 1                    -- Error [E0905]: 'pub' prohibited in executable root
```

- **Signature (`E0903`, `E0904`, `E0612`)**: `main` must be a non-public, non-generic ordinary `fn` at the executable root taking `()` and returning `()` or `!<(), str>` (`E0903` if missing, `E0904` if malformed or inside `sub`). It may declare `@io` (`E0612` on unhandled user-defined `eff`), and may additionally declare `@Ffi::Async` on asynchronous host targets (`js/node`, `js/browser`, `py`).
- **Exit status**: Returning `()` / `Ok()` exits `0`; returning `Err(msg)` prints `msg` + `\n` to stderr and exits `1`.

### Target-Scoped Foreign Declarations

Target-scoped `[pub | pkg] ffi(<TargetPath>[: "<ModuleSpec>"]) <PascalCase> { ... }` blocks declare named non-isolated foreign function namespaces directly inside regular `.ril` modules (at module or `sub` top level), keeping external FFI bindings cleanly distinct from Ril module `use` imports and matching `eff` visibility and scoping rules (visibility belongs on the `ffi` header; metadata attributes on the block fail `E0708`; inner `fn`s see enclosing module types and `sub`-sealed representations, and are accessed via `Name::fn_name`):
- **Target matching, module specifiers & capability gating (`E0120`, `E0911`)**: Active compilation targets (`native`, `c`, `js/node`, `js/browser`, `py`) match exact `TargetPath`s or parent prefixes (`ffi(js)` matches both `js/node` and `js/browser`; `ffi(c)` matches both `c` and `native`; `ffi(py)` matches `py`). JS and Python `ffi` blocks accept an optional `: "<ModuleSpec>"` plain double-quoted module specifier inside the parentheses (e.g. `ffi(js: "./host.mjs") Host { ... }` or `ffi(py: "math") PyMath { ... }`); omitting it resolves the companion `<stem>.ffi.js` / `<stem>.ffi.py` file, while supplying a string specifier on `ffi(c)` fails `E0120`. Target `c` implicitly includes `"gc"` in `no` (GC runtime is disallowed on `c`). Unrecognized foreign target names fail `E0911` eagerly; known cross-target `ffi` blocks and target-unavailable host bridges (such as `Fs::host`, `Env::host`, `Process::host`, `Os::host`, `Io::host`, `Time::host`, or `Net::host` on `js/browser`) defer `E0911` until after `meta if` branch pruning so multi-target packages can co-locate platform adapters gated by `Platform::IS_C_FAMILY`, `Platform::IS_JS`, `Platform::IS_PY`, `Platform::HAS_OS_HOST`, and `Platform::HAS_ASYNC_HOST`. Pure effects and browser-safe bridges (`Fs::memory`, `Time::sim`, `Net::sim`, `Io::output_host`, `Time::clock_host`) remain available on all targets. See [Packages, Targets, and Toolchain](#packages-targets-and-toolchain) for manifest rules, cross-compilation triples, and emitted FFI artifacts.
- **Foreign signatures (`E0120`, `E0401`, `E0538`, `E0620`, `E0628`, `E0702`, `E0703`)**: Each `ForeignFnItem` is bodyless (`E0120` on bodies), non-generic (`E0702`), non-`main` (`E0904`), and must declare explicit `@io` or `@no(io)` (for pure foreign helpers); JS and Python targets additionally admit `@Ffi::Async` (which forbids call-scoped `ref` / `mut` parameters, `E0401`). `ffi(c)` forbids `@Ffi::Async`, `^mut`, and returned callables, while permitting C callback parameters that declare `@no(panic)` (`E0628`) and forbid `@ctl` / `^mut`. `@no(panic)` on an `ffi` function is soundly restricted (`E0628`) to functions returning `!<T, Ffi::Error>` / `!<T, Ffi::Fault>` or total unrefined C boundary types. `via`, `&up(...)`, open effects (`@..`), and `Ctl<...>` continuations are prohibited across FFI boundaries.
- **Failure & `std/ffi` contracts**: Functions returning normalized `!<T, Ffi::Error>` (JS and Python targets) or zero-GC flat `!<T, Ffi::Fault>` (`OutOfRange`, `NonFinite`, `InvalidTag`, `InvalidHandle`, `LengthMismatch`, `OutOfMemory`, `HostError(I32)`, C/native targets) catch host errors and boundary schema mismatches as values without introducing implicit `@panic` (legal inside `defer` under implicit `@no(ctl, panic)`). All other non-total return types carry `@panic` and fail immediately on host error or contract violation.
- **Zero-compromise access modes & handle safety**: `ffi` blocks preserve Ril access modes (`let`, `ref`, `mut`, plus `^mut` on JS/Python) with zero unsafe shortcuts: runtimes enforce deep immutability, post-return `ref`/`mut`/callback revocation, atomic `mut` rollback on host error or validation failure, persistent `^mut` validating proxies (JS/Python), UTF-8 validation on `str`, zero-copy external `ref`/`mut []T` and `Sys::Buffer<T>` views inside `ffi(c)` (with C/Native library entry null and alignment validation), zero-copy scalar `Sys::Buffer<T>` views across JS (`TypedArray` — `Uint8Array` through `BigInt64Array`/`Float32Array`/`Float64Array`, reclaimed/detached on exit/throw via `ArrayBuffer.prototype.transfer()`) and Python (`memoryview` — writable for `mut`, read-only for `ref`, released in `finally`; flat-record buffers remain opaque), strict zero-capture C function pointers (`fn(...) @no(gc, ctl, panic) &no(up) -> R`, rejecting capturing closures with `E0534`), generation-checked `Ffi::Handle` (`type(sub) nom` wrapping `.{ slot: U32, gen: U32 }`), and register-passed 8-byte must-consume `linear Ffi::OwnedHandle<Tag>` handles for `ffi(c)` (`E0301`/`E0327`/`E0356`/`E0536`/`E0625`). Library root `pub fn` exports are uniform across `--target native|c|js/*|py` (`--unit lib|cdylib`) and accept optional `meta[Ffi::Symbol::("...")]` export names.

### Prelude Scope

The implicit prelude (`std/prelude.ril`) encloses every compilation unit and inline `sub`. Normative standard-library design rules live in [STD_GUIDELINES.md](STD_GUIDELINES.md); this specification defines only the language-coupled bindings below, while full standard-library APIs are documented directly in `std/*.ril`:
- **Language-coupled types & effects**: Primitive types, `Option<T>` (`?T`, `Some`, `None`), `Result<T, E>` (`!<T, E>`, `Ok`, `Err`), `Ordering`, `Panic::Report`, built-in `Set<T>`, `Ctl::Signature` and `Ctl<F |> Signature>` (from `std/ctl`), closed type set `Orderable` (`int | f32 | f64 | str | bytes`), foundational range/refinement aliases (`Nat`, `Positive`, `U8`–`U64` including `U62`, `I8`–`I64`, `UnicodeScalar`), and `@io`.
- **Language-coupled primitives & erased operators**: `len`, `clone`, `panic`, `Panic::recover`, `Panic::message`, `Ctl::resume`, `Ctl::unwind`, the five irreducible erased `std/core` primitives (`Len`, `Pre`, `pkg KeyIn`, `IsTag`, `All`), and the `Meta` static-introspection namespace.
- **Prelude-reexported modules**: `Core`, `Ctl`, `Meta`, `Array`, `Bytes`, `Float`, `Int`, `Map`, `Math`, `Option`, `Result`, `Set`, and `String`.
- **Opt-in standard library (`std/*`)**: Opt-in collections (`deque`, `heap`), low-level pure utilities (`bits`, `endian`), systems/FFI/concurrency modules (`ffi`, `sys`, `parallel`, `sync`, `task`, `async_io`), host/capability modules (`platform`, `io`, `time`, `env`, `path`, `fs`, `net`, `process`, `random`, `os` — exposing structured `Error` enums + zero-GC `message` across `Io`/`Env`/`Fs`/`Process`/`Net` and bridging capability effects to `@io` via target-compatible `with fn` `host` / `output_host` / `clock_host` / `system_clock_host` or deterministic simulators/test doubles such as `Io::capture`, `Env::fake`, `Fs::memory` (including `read_link`, `symlink`, `sync`, `set_mode`, and crash-safe `write_atomic`), `Time::sim` (virtual monotonic clock + native suspendable `@ctl` `Sleep::sleep_ms` + `Time::sleep_budget`) & `Time::system_clock_fake`, `Net::sim` (native suspendable `@ctl` DNS/TCP/UDP and `Net::Unix` `AF_UNIX` networking, `TcpOptions` / `TcpListenOptions`, flat zero-GC `Net::Error`, `NativeSys` `Net::{tcp,unix}_into_fd`, and configurable `@Time::Sleep` latency/UDP drop simulation), `Random::seeded` (deterministic SplitMix64 `@Random::Entropy`), `Task::sim` (seeded deterministic M:N fiber scheduler + virtual time), and `AsyncIo::sim` (virtual zero-copy DMA ring with `@Time::Sleep` latency), plus `std/sys` providing zero-GC linear packed `Buffer` (unified with `Core::len`/`Len`/`LenEq`/`InBounds`, borrowed contiguous views `ref []T` / `mut [n]T`, `Array::split_mut`, and `Sys::Buffer::split_mut`, supporting `n == 0`, scalars including `U64`/`I64`, and `Meta::FlatRecord` records, proved indexing, and bulk `fill`/`copy_from`/`copy_within`/`equal`/`resize`), `Layout` (`Sys::Layout` + zero-padding `Sys::write_bytes`), `Atomic` (stack-scoped, heap, and immortal `.bss` `static_cell` memory-ordered atomics), `Region` and `linear RegionToken` handles, `Sys::Arena::{fixed, frame, scoped, in_region}` bump-region boundary functions (passing scoped `ref RegionToken` parent handles and returning `!<T, AllocError>` with cross-frame LIFO OOM unwinding and static Horn `alloc_region` escape checking), `Format` (`write_u32`/`write_u64`/`write_i32`/`write_i64`/`write_hex*`/`write_bytes`/`write_str`/`write_f64`/`write_f32`/`parse_*` returning flat `!<..., FormatError>`), zero-copy `Sys::Io` over `ref []U8` / `mut [n]U8` with linear `Fd` `open`/`close`/`read`/`read_exact`/`write`/`write_all`/`poll`/`poll_many`/`set_nonblocking`/`sync`/`datasync`/`ioctl_int`/`ioctl_bytes`/`read_stdin`/`write_stdout`/`write_stderr` and zero-alloc linear `Sys::Mmap` (`map`/`unmap`/`len`/`read_into`/`write_from`), `std/random` providing `Random::fill` over `mut [n]U8` (host CSPRNG across Native/hosted C11/JS/Python, rejected on `--freestanding`) and `@Random::Entropy` (`next_bytes`, `next_u64`, `next_bool`, `next_f64`, `next_range`, `shuffle`, `host`, `seeded`), `std/parallel` providing structured fork-join `Parallel::join` and `Parallel::available_parallelism`, `std/sync` providing `Sync::host`, `Sync::Mutex`, `Sync::Channel`, and `@gc` lock-free RCU `Sync::SharedCell`, `std/task` providing structured M:N fiber concurrency `Task::{scope, spawn, await, join, race, race_any, timeout, wait_fd, yield_now, blocking, Notify, Watch, host, sim}`, `std/process` providing subprocess execution (`Runner`, `Child::{spawn, spawn_piped, wait, try_wait, kill, cleanup}`, `exec`), cooperative OS signals (`Signal`, `SignalKind`, `signal_host`, `signal_sim`), and `std/async_io` providing `@no(gc, alloc)`-compatible zero-copy async I/O `AsyncIo::{Operation, submit_read, submit_write, wait, finish, cancel, host, sim}`) and native testing (`std/test` — `Test::{Case, assert, assert_eq, tag, ...}`) are imported explicitly via `use std/<name>`.

#### Built-in Foundational Operations

| Built-in | Canonical signature | Phase & specification |
| :--- | :--- | :--- |
| `len` | `pub ref fn len<T \|> HasLen>(ref item: T) -> int` | Dual-phase: scalar count of `str`, byte count of `bytes`, element/entry count of `[]T`, `[K: V]`, `Set<T>`, `Sys::Buffer<T>` (admits plain or `ref` on collections and `Sys::Buffer<T>`; `E0401` on `ref str` / `ref bytes`; erased static-layer equivalent is `Len<xs>`) |
| `clone` | `pub ref fn clone<T \|> Meta::Composite>(ref value: T) -> new T` | Dual-phase: deep copy of a clonable composite graph into isolated `new T` (`E0301` on value-type or callable roots and graphs containing `Ctl<...>`, `E0530` on live callable environments) |
| `Len` / `Pre` / `KeyIn` / `IsTag` / `All` (`std/core`) | `pub type fn Len<xs: T, T \|> HasLen> -> int`<br>`pub type fn Pre<x: T, T> -> T`<br>`pkg type fn KeyIn<key: C \|> KeyType, c: C, C> -> bool`<br>`pub type fn IsTag<x: T, tag: str, T> -> bool`<br>`pub type fn All<xs: []T, p: type fn(T) -> bool, T> -> bool` | Static erased verification primitives (`E0810` at runtime; `pkg KeyIn` backs `in(k, c)` / `k \|> in(c)`) |
| `Ctl::resume` / `Ctl::unwind` (`std/ctl`) | `pub fn resume<F \|> Signature, V, R>(k: Ctl<F>, value: V) -> R`<br>`pub fn unwind<F \|> Signature>(k: Ctl<F>) -> ()` | Runtime (exported via `std/ctl` and prelude `Ctl`): `Ctl::resume(k)` (for unit ops) or `Ctl::resume(k, v)` consumes linear `k: Ctl<F>` and resumes the delimited continuation (`E0338` on direct `k(...)`, `E0549` on reuse, `E0534` if used as first-class value); `Ctl::unwind(k)` (`E0301` on non-`Ctl<...>`, `no_ctl`, legal inside `defer`) synchronously unwinds `k`'s armed `defer` frames LIFO and returns `()` while charging `k`'s residual `&S`, `@io`, and `fn`-op `@Eff` labels (`E0810` in static eval) |
| `Panic::recover` (`std/core`) | `pub fn recover<T>(action: fn() @.. @no(ctl, io) &detach -> via T) @gc @no(panic) -> via(action) !<T, Panic::Report>` | Runtime: panic-isolated containment bounded directly by `&detach` and `@.. @no(ctl, io)` (`E0534`/`E0628`) |
| `Panic::message` (`std/core`) | `pub fn message(report: Panic::Report) -> str` | Runtime: extracts human-readable message from `Panic::Report` (`E0810` in static eval) |
| `Meta::type_name` | `pub meta fn type_name<T>(target: type<T>) -> str` | Static only: diagnostic display string of `T` |
| `Meta::type_kind` | `pub meta fn type_kind<T>(target: type<T>) -> Meta::TypeKind` | Static only: universal scope-invariant 12-variant `Meta::TypeKind` classification of `T` |
| `Meta::is_writable` / `is_composite` / `is_linear` / `is_flat` / `is_portable` | `pub meta fn is_*<T>(target: type<T>) -> bool` | Static only: universal scope-invariant `bool` predicates |
| `Meta::size_of` / `align_of` / `offset_of` | `pub meta fn size_of<T \|> Meta::Flat>(target: type<T>) -> Nat`<br>`pub meta fn align_of<T \|> Meta::Flat>(target: type<T>) -> Positive`<br>`pub meta fn offset_of<T \|> Meta::FlatRecord>(target: type<T>, meta key: str \|> KeyOf<T>) -> Nat` | Static only: target-dependent byte size, alignment, and record field offset of flat zero-GC types (respecting `Sys::Layout`) |
| `Meta::field_keys` / `fields` | `pub meta fn field_keys<T \|> Meta::Record>(target: type<T>) -> []str`<br>`pub meta fn fields<T \|> Meta::Record>(target: type<T>) -> []Meta::Field` | Static only: field key array (`[]str`) or `Field` descriptors (`key`, `slot`, `access`, `has_default`) of fully accessible record `T` (`E0301` non-record, `E0308` sealed representation/field) |
| `Meta::tuple_arity` | `pub meta fn tuple_arity<T \|> Meta::Tuple>(target: type<T>) -> int` | Static only: tuple element count (`0` for `()`; `E0301` non-tuple, `E0308` sealed representation) |
| `Meta::sum_tags` / `sum_cases` | `pub meta fn sum_tags<T \|> Meta::Sum>(target: type<T>) -> []str`<br>`pub meta fn sum_cases<T \|> Meta::Sum>(target: type<T>) -> []Meta::SumCase` | Static only: case tags (`[]str`) or `SumCase` descriptors (`tag`, `arity`) of accessible sum `T` (`E0301` non-sum, `E0308` sealed sum) |
| `Meta::attributes` | `pub meta fn attributes<E, A>(target: E, attribute: type<A>) -> []A` | Static only: unified declaration-level (`<T>`, `<fn>`, `<@Eff>`, `<Eff::op>`, `<Eff::["op"]>`, `<Sub>`, `<Sub::["fn"]>`) and member-level (`<T.field>`, `<T.[key]>`, `<Sum::Variant>`, `<Sum::[tag]>`) attribute reflection in source order |
| `Meta::operations` / `functions` | `pub meta fn operations<E>(target: E) -> []str`<br>`pub meta fn functions<S>(target: S) -> []str` | Static only: enumerates declared operation names of quoted effect `<@Eff>` or visible function names of quoted `sub`/module `<Sub>` in UTF-8 byte order |
| `Meta::default_value` | `pub meta fn default_value<T \|> Meta::NominalRecord>(target: type<T>, meta key: str \|> Meta::KeyOf<T>) -> ?T.[key]` | Static only: evaluates static default value of root field `key` (`Some(val)` / `None`; `E0814` non-static default, `E0816` non-meta value) |
| `Meta::embed_text` / `embed_bytes` | `pub meta fn embed_text(path: str) -> str`<br>`pub meta fn embed_bytes(path: str) -> bytes` | Static only: embeds a static asset file relative to `[resources] roots` as a UTF-8 string (`\r\n -> \n`) or raw bytes (`E0208`, `E0815`) |
| `Meta::compile_error` | `pub meta fn Meta::compile_error(message: str) -> never` | Static only: emits compile-time diagnostic `E0832` with `message`, anchored at the enclosing type/meta instantiation site |
| `Meta::assert` | `pub meta fn Meta::assert(condition: bool, message: str = "static assertion failed") -> () where -> (condition)` | Static only (`std/meta`): emits compile-time diagnostic `E0830` with `message` when `false` and injects `condition` as a postcondition fact |
| `panic` | `pub fn panic(message: str) -> never` | Dual-phase: LIFO panic unwinding at runtime; `E0831` in static eval |
| `Test::assert` (`std/test`) | `pub fn Test::assert(condition: bool, message: str = "Test::assert failed") -> () where -> (condition)` | Runtime test assertion (`use std/test`): panics with `message` when `false` and injects `condition` as a postcondition fact |

- **Unified keyword membership `in(x, target)` (`x |> in(target)`) & higher-order `type fn(...) -> ...`**: `in(x, target)` (and `x |> in(target)`) serves uniformly in both runtime/`meta` expressions and erased static `type`/`|>` positions:
  - In runtime/`meta` expressions: $O(1)$ membership for `int`/`f64` ranges (NaN-safe, single evaluation of `x`), `Map`/`Set` (seeding static membership into the solver), and `meta` closed type sets (`in(<T>, <Orderable>)`). Runtime `in(x, PredicateTypeFn)` fails `E0810`; `Array`/`str`/`bytes`, bare `..`, user overloading, and first-class `in` values are forbidden.
  - In erased static `type`/`|>` positions: accepts ranges, unary predicates (`Nat`, `Positive`), and `Map`/`Set` containers (backed by `pkg KeyIn` and static-only higher-order `type fn(...) -> ...`, `E0810` in runtime/`meta` positions).

### Module Interface Compatibility

Separate compilation validates binary interface compatibility (`E0552`) between a published module interface (`.rili`) and a revised implementation (`ril check --emit-interface` / `--verify-compat`):

- **Signature & contract variance**: Permits contravariant plain/`ref` parameter and entry-`where` weakening, invariant `mut`/`^mut` parameter and `^mut` return matching, covariant return and exit-`where ->` tightening, bidirectional public `type` alias/invariant/predicate equivalence, target and zero-GC runtime ABI matching, and monotonic `@diverge` / `@no(gc)` tightening.
- **Modes, effects & sealed boundaries**: Preserves parameter labels/defaults, `via` joint mode summaries, effect op kinds (`fn` vs. `@ctl`), `no_ctl` constraints on open `@..` callbacks used in `defer` or `fn` arms, path-level callable provenance/snapshot contracts, and value-vs-`Writable` / must-consume status across `sub`/`pkg`-sealed boundaries (`E0552` on breaking change). Shared-library (`cdylib`) exports additionally forbid `^mut` parameters and escaping mutable callables across the library boundary.

### Packages, Targets, and Toolchain

- **Package & workspace manifests (`ril.toml`)**: Configures `[package]` (`name`, `entry`, `target`, `no`), `[workspace]` (`members = [...]` for multi-package multi-target repositories, supporting virtual workspaces and root+workspace hybrids while rejecting nested `[workspace]` manifests), `[dependencies]`, `[dev-dependencies]`, `[resources]` (`roots`, default `["assets"]`), `[targets]` (`paths`, `exclude`), `[test]` (`timeout_ms`, `gc_stress`, `backend`), `[lint]` / `[lint.options]`, and per-target `[target.*]` settings (`native`, `c`, `"js/node"`, `"js/browser"`, `py`). `package.no` accepts only built-in lowercase atoms (`"gc"`, `"alloc"`, `"ctl"`, `"block"`, `"io"`, `"panic"`, `"abort"`, `"diverge"`, `"all"`), rejecting Ril `eff` aliases and rejecting `test.gc_stress = true` whenever `"gc"` is active. Workspace commands (`check`, `build`, `test`, `fmt`, `lint`, `fix`) accept `--workspace` and `-p <name>` / `--package <name>`, resolving each member's relative `out_dir`, `sysroot`, and `rt_dir` against that member's `ril.toml`, while `ril test --workspace` verifies each member under its configured `target`/`no` and executes its unit tests natively.
- **Compilation targets & `no` defaults**:
  - `native` (default `no = []`): Cranelift JIT/AOT executables, objects, static libraries (`--unit lib`: `.a`/`.h`/`.rili`), and shared libraries (`--unit cdylib`: `.so`/`.dylib`/`.dll` + `.h`/`.rili`), supporting end-to-end 64-bit `--triple <arch>-<vendor>-<os>[-<env>]` cross-compilation and cross-linking (`[target.native]` `triple`, `linker`, `sysroot`, `rt_dir`, `ldflags` and CLI `--linker`, `--sysroot`, `--rt-dir`). Cross-linker resolution follows `--linker` > `[target.native].linker` > `$CC_<triple>` > triple GCC / Clang / `zig cc` without silently falling back to the host linker, passes `-static` for `*-musl` executables, resolves cross archivers (`$AR_<triple>` / triple `ar` / `llvm-ar` / `zig ar`), and discovers prebuilt runtime archives via `RIL_RUNTIME*_ARCHIVE` > `--rt-dir` > `RIL_RT_DIR` > `<exe>/<triple>` & `<exe>/../lib/ril/rt/<triple>` before cached Cargo builds. Automatically strips the GC runtime to `lang-rt-core` when `"gc"` is in `no` or `main` is GC-free.
  - `c` (default `no = ["gc"]`): Strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) with on-demand tree-shaken `ril_core_rt.h`, `--freestanding` (zero OS headers, 32-bit-MCU-safe, narrow `int8_t`..`uint32_t` lowering, `Sys::Mmio`, `Sys::Static`, `Sys::Interrupt`), `--unit lib` `.h` exports, and `--unit cdylib` shared libraries. `"gc"` and `"alloc"` in `no` are valid only on `native` and `c`.
  - `js/node`, `js/browser` (default `no = []`): Tree-shaken ESM `.mjs`, source maps, and `.d.ts` declarations (`@Ffi::Async`, `@Net`, `@Time`, `@Task` bridged to JS `Promise`s; scalar `Sys::Buffer<T>` mapped zero-copy to `TypedArray`).
  - `py` (default `no = []`): Tree-shaken Python 3.12+ `.py` modules and `.pyi` stubs (bridging async effects to `asyncio`, emitting synchronous `_run_sync` when unused; scalar `Sys::Buffer<T>` mapped zero-copy to `memoryview`).
- **FFI companion artifacts**: `ffi(c)` emits `<stem>.decl.h` and links companion `<stem>.ffi.c`; `ffi(js)` / `ffi(js/*)` validates against `*.decl.d.ts`; `ffi(py)` validates against `*.decl.pyi`. Library root `pub fn` exports across all targets accept optional `meta[Ffi::Symbol::("...")]` export names; `--unit cdylib` emits a stateless zero-GC shared library alongside `<stem>.h` and `<stem>.rili`.
- **CLI & inspection (`ril`)**: `ril check`, `ril build`, `ril run`, `ril test` (`--doc`, `--suite`, `--sync-spec-md`), `ril fmt`, `ril lint`, `ril fix`, `ril target` (`check-rt`, `build-rt`), `ril inspect`, `ril lsp`, and `ril emit-ir`. `ril inspect std` (and `ril inspect std/<module> --no <list>`) classifies every public stdlib function into `no_alloc`, `alloc`, `poly`, or `gc`.

---

## Diagnostic Error Codes Summary

### Source Text, Identifiers, and Syntax

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0101`** | [`InvalidIdentifierCasingError`](#identifiers-and-casing-invariants) | Identifier violates required casing (`ValueName`, `PascalCase`, or `ScreamingSnakeCase`). |
| **`E0102`** | [`MalformedIdentifierSyntaxError`](#identifiers-and-casing-invariants) | Identifier contains invalid character sequence or malformed underscore/digit form. |
| **`E0103`** | [`PatternCasingCollisionError`](#identifiers-and-casing-invariants) | Pattern identifier casing collides with constructor or constant binding rules. |
| **`E0104`** | [`InvalidSourceEncodingError`](#character-set-and-encoding) | Source file is not valid UTF-8. |
| **`E0105`** | [`InvalidSourceCharacterError`](#character-set-and-encoding) | Disallowed or unrecognized character in source text. |
| **`E0107`** | [`UnterminatedStringLiteralError`](#text-and-byte-literals) | String or raw string literal reaches end of input without closing delimiter. |
| **`E0108`** | [`InvalidEscapeSequenceError`](#text-and-byte-literals) | Unrecognized escape sequence inside string or byte literal. |
| **`E0109`** | [`InvalidUnicodeScalarError`](#text-and-byte-literals) | Invalid or out-of-range Unicode scalar value in `\u{...}` escape. |
| **`E0110`** | [`InvalidByteLiteralError`](#text-and-byte-literals) | Malformed byte literal or non-ASCII/invalid escape in `bytes"..."` or `bytes#"..."#`. |
| **`E0111`** | [`MalformedNumericLiteralError`](#numeric-literals) | Invalid integer or floating-point literal prefix, digits, separators, or exponent. |
| **`E0112`** | [`MalformedInterpolationError`](#text-and-byte-literals) | Malformed `{...}` string interpolation expression. |
| **`E0113`** | [`ReservedIdentifierError`](#keywords) | Reserved keyword used where an identifier is required. |
| **`E0120`** | [`UnexpectedTokenError`](#syntactic-diagnostic-conditions) | Unexpected token encountered while parsing a grammar production. |
| **`E0121`** | [`UnexpectedEndOfSourceError`](#syntactic-diagnostic-conditions) | Premature end of source file inside an incomplete construct. |
| **`E0122`** | [`UnclosedDelimiterError`](#syntactic-diagnostic-conditions) | Opening delimiter (`(`, `[`, `{`, or `<`) has no matching closer. |
| **`E0123`** | [`MismatchedDelimiterError`](#syntactic-diagnostic-conditions) | Closing delimiter does not match the active opening delimiter. |
| **`E0124`** | [`MissingTokenError`](#syntactic-diagnostic-conditions) | Required punctuation, keyword, or syntax element is missing. |

### Names, Initialization, and Field Identity

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0201`** | [`PrivateItemAccessError`](#module-imports-and-visibility) | Access to a private or `pkg`-restricted item outside its visible scope. |
| **`E0202`** | [`TopLevelSideEffectError`](#modules-and-compilation-units) | Side-effecting statement or expression placed at module top level. |
| **`E0203`** | [`DuplicateDeclarationError`](#identifiers-and-casing-invariants) | Duplicate declaration or disallowed shadowing (only inner-block locals may shadow outer locals). |
| **`E0204`** | [`UnresolvedIdentifierError`](#identifiers-and-casing-invariants) | Reference to an undefined value, type, or module identifier. |
| **`E0205`** | [`QuestionMarkOutsideFunctionError`](#pipeline-and-fallible-operators) | Fallible propagation operator `?` used outside a function body. |
| **`E0207`** | [`UseBeforeInitializationError`](#block-expressions-and-local-declarations) | Local binding read or referenced before it is initialized. |
| **`E0208`** | [`ModuleNotFoundError`](#module-imports-and-visibility) | Missing module, unfolded directory-module import, self-import, or cross-directory/package import cycle. |
| **`E0209`** | [`UnresolvedModuleMemberError`](#module-imports-and-visibility) | Qualified member does not exist in the target module or `sub`. |
| **`E0210`** | [`DuplicateFieldError`](#record-types-and-open-record-tails) | Same field name appears more than once in a record type, literal, or pattern. |
| **`E0212`** | [`OverlappingRowFieldError`](#record-types-and-open-record-tails) | Open record row spread overlaps an explicit or sibling field name. |
| **`E0213`** | [`ConflictingVariantSpreadError`](#sum-variant-spreading-and-subset-conversion) | Sum variant spread introduces conflicting variant names or payload types. |

### Types, Expressions, Generics, and Patterns

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0301`** | [`TypeMismatchError`](#diagnostic-classification) | Expression, pattern, or argument type does not match the expected type. |
| **`E0302`** | [`UnexpectedFieldError`](#record-types-and-open-record-tails) | Record literal or pattern provides a field absent from the expected closed record type. |
| **`E0303`** | [`NonExhaustiveMatchError`](#pattern-matching) | `match` arms do not cover every reachable variant or static domain value. |
| **`E0305`** | [`NominalTypeMismatchError`](#nominal-types-type-aliases-and-representation-visibility) | Distinct nominal types used interchangeably where exact nominal identity is required. |
| **`E0306`** | [`TypeKindMismatchError`](#generic-parameters-defaults-and-static-kinds) | Generic argument kind mismatches the parameter kind or bound. |
| **`E0307`** | [`MissingFieldError`](#record-types-and-open-record-tails) | Record literal omits a required field that has no default value. |
| **`E0308`** | [`OpaqueBoundaryViolationError`](#nominal-types-type-aliases-and-representation-visibility) | Direct construction, unwrapping, matching, or field access across a `sub`/`pkg`-sealed boundary. |
| **`E0310`** | [`InvalidatedNarrowingAccessError`](#flow-sensitive-type-narrowing) | Narrowed binding accessed after an operation that invalidates the narrowing. |
| **`E0311`** | [`ContradictoryNarrowingError`](#flow-sensitive-type-narrowing) | Flow-sensitive type narrowing produces an impossible or contradictory type. |
| **`E0312`** | [`TupleIndexOutOfBoundsError`](#array-map-set-and-tuple-types) | Tuple projection index `.N` is outside the tuple arity. |
| **`E0313`** | [`CyclicTypeAliasError`](#type-identity-and-subtyping) | Transparent type alias expands cyclically without nominal indirection. |
| **`E0314`** | [`ArityMismatchError`](#parameter-modes-caller-obligations-and-defaults) | Call or constructor supplies the wrong number of arguments. |
| **`E0315`** | [`EscapingLocalNominalTypeError`](#block-expressions-and-local-declarations) | Block-local nominal type escapes its defining block in a value or signature. |
| **`E0316`** | [`NonTrailingDefaultGenericParamError`](#generic-parameters-defaults-and-static-kinds) | Generic parameter with a default precedes a required generic parameter. |
| **`E0317`** | [`FunctionDefaultGenericProhibitedError`](#generic-parameters-defaults-and-static-kinds) | Function declares default generic arguments (permitted only on type definitions). |
| **`E0318`** | [`UntaggedUnionTypeError`](#generic-parameters-defaults-and-static-kinds) | Closed type set (`A \| B`) used outside generic bounds, `<...>` quotes, or `meta match` patterns. |
| **`E0319`** | [`BareTypeInExpressionContextError`](#static-type-values-and-type-quotation) | Type name used directly in an expression context without `<...>` quotation. |
| **`E0320`** | [`ForwardTypeDefaultReferenceError`](#generic-parameters-defaults-and-static-kinds) | Generic parameter default references a later generic parameter. |
| **`E0321`** | [`NormallyCompletingElseError`](#let-else-bindings) | `let ... else` fallback block can complete normally instead of diverging (`never`). |
| **`E0322`** | [`WildcardExpressionError`](#identifiers-and-casing-invariants) | Wildcard `_` used as a value expression rather than a discard pattern or binder. |
| **`E0323`** | [`InvalidStaticValueParamError`](#generic-parameters-defaults-and-static-kinds) | Static refinement, nominal or Pack/Unpack invariant, or static value argument cannot be proved. |
| **`E0324`** | [`DynamicRecordIndexProhibitedError`](#record-types-and-open-record-tails) | Dynamic indexing (`rec[k]`) attempted on a record value. |
| **`E0325`** | [`DuplicateArgumentError`](#default-parameters-and-named-arguments) | Same parameter supplied more than once at a call site. |
| **`E0326`** | [`LiteralOutOfRangeError`](#numeric-literals) | Numeric literal falls outside the representable range of the target type. |
| **`E0327`** | [`UnsupportedOperandTypeError`](#arithmetic-bitwise-relational-and-logical-operators) | Unary or binary operator applied to unsupported operand types. |
| **`E0328`** | [`InvalidCollectionKeyTypeError`](#arithmetic-bitwise-relational-and-logical-operators) | `Map`/`Set` key type lacks required equality/ordering, or empty collection lacks concrete key/element type. |
| **`E0330`** | [`BareEffectTypeAliasError`](#type-definition-boundaries) | Bare effect label (`@Eff`) used as a standalone type alias. |
| **`E0331`** | [`BareStateAnnotationTypeAliasError`](#type-definition-boundaries) | Bare state clause (`&...`) used as a standalone type alias. |
| **`E0332`** | [`VariantEffectOrStateError`](#type-definition-boundaries) | Sum variant payload carries bare effect or state annotations outside a callable type. |
| **`E0333`** | [`FieldEffectOrStateError`](#type-definition-boundaries) | Record field carries bare effect or state annotations outside a callable type. |
| **`E0334`** | [`GenericEffectOrStateConstraintError`](#type-definition-boundaries) | Generic bound constrains an effect or state annotation outside valid callable-type positions. |
| **`E0335`** | [`TypeFunctionEffectOrStateError`](#type-definition-boundaries) | Pure `type` function signature declares effects or state clauses. |
| **`E0336`** | [`UnknownFieldError`](#record-types-and-open-record-tails) | Field access names a field absent from the receiver record type. |
| **`E0337`** | [`InvalidMemberProjectionError`](#indexing-slicing-and-static-field-projection); [Anonymous Functions, Trailing Closures, and Projection Accessors](#anonymous-functions-trailing-closures-and-projection-accessors) | Member projection (`.field`, `.N`, `._`, or `.[k]`) applied to an incompatible target type. |
| **`E0338`** | [`NonCallableInvocationError`](#default-parameters-and-named-arguments) | Call syntax applied to an expression whose type is not callable. |
| **`E0339`** | [`UnknownNamedArgumentError`](#default-parameters-and-named-arguments) | Named argument label does not match any parameter of the callee. |
| **`E0340`** | [`GenericArityMismatchError`](#generic-parameters-defaults-and-static-kinds) | Wrong number of generic arguments supplied to a parameterized type or function. |
| **`E0341`** | [`InvalidMappedRecordKeyTypeError`](#static-introspection) | Record comprehension key or `T.[k]` key expression does not evaluate to a static string key. |
| **`E0344`** | [`InsufficientTypeInformationError`](#generic-parameters-defaults-and-static-kinds); [Anonymous Generalization and Fixed Storage](#anonymous-generalization-and-fixed-storage) | Insufficient context to infer a generic argument, empty `[]`/`[:]`, or closure parameter type. |
| **`E0345`** | [`PartialPatternBindingError`](#let-else-bindings) | Refutable pattern used in an irrefutable `let` binding without an `else` clause. |
| **`E0346`** | [`OrPatternBindingMismatchError`](#pattern-matching) | Branches of an `\|` or-pattern bind different variable sets or incompatible types. |
| **`E0347`** | [`DuplicatePatternBindingError`](#pattern-matching) | Same variable name bound more than once within one pattern. |
| **`E0348`** | [`InvalidRangePatternError`](#pattern-matching) | Range pattern bounds are inverted, non-constant, or use an unsupported type. |
| **`E0349`** | [`InvalidPatternExpressionError`](#pattern-matching) | Disallowed or non-constant expression used inside a pattern. |
| **`E0350`** | [`NonBooleanConditionError`](#conditional-and-loop-expressions) | Condition of `if`, `match` guard, or logical operator does not have type `bool`. |
| **`E0351`** | [`IncompatibleBranchTypesError`](#type-identity-and-subtyping) | Branches of `if` or `match` produce incompatible types. |
| **`E0352`** | [`InvalidIndexTargetError`](#indexing-slicing-and-static-field-projection) | Indexing or slicing applied to a type that does not support it. |
| **`E0356`** | [`InvalidMemberModeError`](#array-map-set-and-tuple-types) | Invalid member access mode (`var`, `ref`, `mut`, `^mut`) on a field, element, or sealed invariant layout. |
| **`E0357`** | [`IncompatibleMemberModeError`](#record-types-and-open-record-tails); [Member Modes and Implicit Schema Parameters](#member-modes-and-implicit-schema-parameters) | Incompatible member access modes across record types, literals, or implicit schema parameters. |
| **`E0359`** | [`InvalidFieldDefaultPlacementError`](#record-types-and-open-record-tails) | Field default value placed in a disallowed record position or conflicting schema. |
| **`E0360`** | [`UnfinishedExpressionHoleError`](#expression-grammar-and-precedence) | Unfinished expression hole (`...`) left in checked source code. |
| **`E0361`** | [`DivisionOrShiftDomainError`](#arithmetic-bitwise-relational-and-logical-operators) | Divisor not statically proved non-zero, or shift count not statically proved non-negative. |
| **`E0362`** | [`UnprovedBoundsError`](#indexing-slicing-and-static-field-projection) | Collection index, slice range, or `Map`/`Set` lookup key not statically proved in bounds or present. |
| **`E0363`** | [`NonStableDependencyPathError`](#static-refinements-termination-and-static-proof-guarantees) | Refinement or dependent type references a mutable or non-stable path. |

### Parameters, Argument Modes, and Defaults

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0401`** | [`ValueTypeReferenceParameterError`](#value-types) | Value-type parameter annotated with `ref`, `mut`, `^mut`, `new`, or `via`. |
| **`E0402`** | [`ValueTypeReferenceModeError`](#value-types) | Value-type binding or expression used with `ref`, `mut`, `^mut`, `new`, `clone`, or `derive`. |
| **`E0403`** | [`VarParameterProhibitedError`](#parameter-modes-caller-obligations-and-defaults) | Function parameter declared with `var` slot reassignability. |
| **`E0404`** | [`MutableParameterDefaultProhibitedError`](#default-parameters-and-named-arguments); [Record Types and Open Record Tails](#record-types-and-open-record-tails) | Default value attached to a `mut`, `^mut`, or `new` parameter or a `var` field. |
| **`E0405`** | [`MissingArgumentModeMarkerError`](#parameter-modes-caller-obligations-and-defaults) | Call site omits a required `mut`, `^mut`, `ref`, or `new` argument marker. |
| **`E0406`** | [`InvalidArgumentModeError`](#parameter-modes-caller-obligations-and-defaults) | Call-site argument mode marker does not match the parameter's mode. |
| **`E0407`** | [`CallableParameterModeMismatchError`](#callable-compatibility) | Callable argument mismatches the expected parameter access mode. |
| **`E0408`** | [`InvalidDefaultParameterReferenceError`](#default-parameters-and-named-arguments); [Record Types and Open Record Tails](#record-types-and-open-record-tails) | Default expression references a forward or disallowed binding. |
| **`E0409`** | [`ImpureParameterDefaultError`](#default-parameters-and-named-arguments); [Record Types and Open Record Tails](#record-types-and-open-record-tails) | Parameter or field default expression performs effects or accesses mutable state. |
| **`E0410`** | [`InvalidMutableArgumentTargetError`](#parameter-modes-caller-obligations-and-defaults) | `mut` or `^mut` argument is not an addressable mutable place. |
| **`E0411`** | [`InvalidNewParameterError`](#parameter-modes-caller-obligations-and-defaults) | `new` parameter used in a position or manner incompatible with unbound fresh-object semantics. |
| **`E0412`** | [`InvalidModeInferencePlacementError`](#access-mode-inference-with-via) | `via` or `-> via T` placed in a disallowed signature or type position. |

### Bindings, State, Access Modes, and Deferred Cleanup

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0501`** | [`ImmutableReassignmentError`](#binding-modes-and-storage-matrix) | Assignment attempts to replace an immutable `let` binding slot. |
| **`E0502`** | [`PinnedBindingReassignmentError`](#binding-modes-and-storage-matrix) | Assignment attempts to replace a pinned `let mut` or `new` binding slot. |
| **`E0503`** | [`InvalidAssignmentTargetError`](#record-construction-and-assignments) | Left-hand side of `=` is not an assignable local, field, or element place. |
| **`E0510`** | [`MissingStateAnnotationError`](#mandatory-signature-inference-and-completion) | Named function omits a required access-mode prefix (`ref fn`/`mut fn`/`^mut fn`), state clause (`&up(...)`, `&env`), or live return-provenance clause (`-> new(...)`). |
| **`E0520`** | [`UnauthorizedMutationError`](#exclusivity-and-authority-escalation-matrix) | Mutation attempted through a read-only (`let` or `ref`) path or without write authority. |
| **`E0521`** | [`InvalidPatternMutableBindingError`](#exclusivity-and-authority-escalation-matrix) | Mutable pattern binding (`mut x`) extracted from an immutable or non-exclusive scrutinee. |
| **`E0522`** | [`InvalidContainerElementModeError`](#exclusivity-and-authority-escalation-matrix) | Stored element or field violates container access-mode or provenance constraints. |
| **`E0523`** | [`MutMutAliasingConflictError`](#exclusivity-and-authority-escalation-matrix) | Two potentially overlapping `mut` paths accessed simultaneously. |
| **`E0524`** | [`ReadMutAliasingHazardError`](#exclusivity-and-authority-escalation-matrix) | Simultaneous `ref`/read access and `mut` write access to potentially aliased storage. |
| **`E0527`** | [`UnusedAuthorityError`](#reachable-authority-use) | Declared `var`, `mut`, shared local, or `^mut` parameter authority is never exercised. |
| **`E0528`** | [`InvalidReturnAuthorityError`](#exclusivity-and-authority-escalation-matrix) | Returned value carries access authority disallowed by the function's return mode. |
| **`E0529`** | [`ExcessiveStateAnnotationError`](#local-state-containment-parameter-mutation-and-sharing) | Named function declares a write-mode prefix, state clause (`&up(...)`, `&env`), or return-provenance entry (`-> new(...)`, `-> via(...)`) not exercised by its body. |
| **`E0530`** | [`IllegalNonClonableAuthorityError`](#deep-immutability) | `clone` or freeze attempted on a value containing non-clonable authority. |
| **`E0531`** | [`InvalidRefSourceError`](#access-reception-and-freeze-tracking) | `ref` binding or argument initialized from an invalid or incompatible source. |
| **`E0532`** | [`ReassignableExclusiveBindingError`](#deferred-cleanup-statements-defer) | `var` binding holds an exclusive or `defer`-guarded resource that forbids slot replacement. |
| **`E0533`** | [`AliasedNarrowingHazardError`](#flow-sensitive-type-narrowing) | Narrowed path may be mutated through an alias while the narrowing is active. |
| **`E0534`** | [`CallableSignatureMismatchError`](#callable-compatibility) | Callable value fails effect, state, provenance, or mode compatibility. |
| **`E0535`** | [`CannotFreezeValueError`](#deep-immutability) | Value cannot freeze into a deeply immutable `let` snapshot while a live outer writer exists. |
| **`E0536`** | [`InvalidDeriveInputError`](#functional-updates-via-derive) | `derive` input is not an immutable `Composite` snapshot. |
| **`E0537`** | [`LiveCollectionInvalidationError`](#indexing-slicing-and-static-field-projection) | Structural collection mutation while a live element `ref`/`mut` view into it is active. |
| **`E0538`** | [`InvalidStateClauseError`](#state-groups-and-captured-layers) | Malformed, duplicate, or unresolved parameter in a `&...` state clause. |
| **`E0543`** | [`UnanchoredRefSourceError`](#access-reception-and-freeze-tracking) | Returned or stored `ref` value lacks a valid live anchor in scope or `-> new(...)` / `-> ref(...)`. |
| **`E0544`** | [`MissingInferredFunctionAnnotationError`](#mandatory-signature-inference-and-completion); [Static Proofs](#static-refinements-termination-and-static-proof-guarantees) | Required signature annotation (state, return mode, or static contract) missing on a named function. |
| **`E0545`** | [`InvalidReturnSourceError`](#return-construction-access-modes-and-sources) | Return provenance (`-> new(...)`, `-> ref(...)`, `-> ^mut(...)`, `-> via(...)`) omits a required source or lists a source that cannot contribute provenance to the return value. |
| **`E0546`** | [`InvalidNewReturnError`](#return-construction-access-modes-and-sources) | `-> new T` function returns a non-writable, already-aliased, or non-fresh object. |
| **`E0547`** | [`InvalidOpenEffectOrStatePlacementError`](#closed-open-and-polymorphic-effect-and-state-sets); [Effect Declarations and Handlers](#effect-declarations-and-handlers) | Open effect/state marker (`@..`, `&..`, `@&`) placed where a closed or concrete signature is required. |
| **`E0548`** | [`InvalidNewSourceError`](#parameter-modes-caller-obligations-and-defaults) | `new` argument or composite field receives a non-fresh or already-aliased object. |
| **`E0549`** | [`UseAfterNewHandoffError`](#new-qualified-locals-and-mode-preserving-reception) | Binding accessed or returned after `new` handoff, linear consumption, or consuming `defer`. |
| **`E0550`** | [`RedundantModeViaError`](#inference-domains-and-signature-completion) | `via` mode variable is redundant (single concrete mode, value type, or open `&..`/`@&` callback parameter). |
| **`E0551`** | [`InvalidPatternDecompositionError`](#pattern-matching) | Pattern destructuring conflicts with access mode, `ref`/`mut` projection, or nominal layout. |
| **`E0552`** | [`IncompatibleInferredInterfaceError`](#inferred-interfaces-and-callable-families); [Module Interface Compatibility](#module-interface-compatibility) | Implementation breaks published `.rili` interface compatibility or callable-family contracts. |

### Effects, Continuations, and Escape

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0604`** | [`ScopedValueEscapeError`](#deferred-cleanup-statements-defer); [Effect Declarations and Handlers](#effect-declarations-and-handlers) | Scoped handle, `ref`, or `with`-bound resource escapes its owning scope or `defer` boundary. |
| **`E0607`** | [`DerivedEscapeError`](#functional-updates-via-derive) | Mutable draft object inside `derive` escapes the `derive` block. |
| **`E0612`** | [`UnhandledEffectError`](#effect-declarations-and-handlers) | Function invokes an effect operation neither handled locally nor declared in its `@Eff` set. |
| **`E0613`** | [`ValueEffectAnnotationError`](#type-definition-boundaries) | Effect annotation attached to a non-callable value type. |
| **`E0616`** | [`DisallowedControlEffectError`](#deferred-cleanup-statements-defer); [Effect Declarations and Handlers](#effect-declarations-and-handlers) | Unhandled `ctl` effect occurs inside `defer`, `derive`, a `fn` handler arm, or across an unguarded linear value. |
| **`E0618`** | [`UnhandledLocalEffectError`](#block-expressions-and-local-declarations) | Block-local effect escapes unhandled beyond its defining block. |
| **`E0620`** | [`InvalidEffectLabelError`](#built-in-system-effect) | Unknown or invalid effect label in `@...` annotation or `with` handler. |
| **`E0621`** | [`InvalidHandlerTargetError`](#effect-declarations-and-handlers) | `with` handler targets an identifier that is not a valid effect or effect operation. |
| **`E0622`** | [`DuplicateHandlerOperationError`](#effect-declarations-and-handlers) | Same effect operation handled more than once in one `with` handler block or record. |
| **`E0623`** | [`EffectOperationKindMismatchError`](#effect-declarations-and-handlers) | `with` handler arm mismatches the declared effect operation kind (`fn` vs. `ctl`). |
| **`E0625`** | [`UnconsumedLinearValueError`](#mandatory-inspection-of-fallible-results-and-must-consume-linear-values); [Effect Declarations and Handlers](#effect-declarations-and-handlers) | Must-consume `linear` value or `ctl` continuation is not explicitly consumed, or wrapped behind `sub`/`pkg` without `linear`. |
| **`E0626`** | [`UnusedEffectError`](#effect-declarations-and-handlers) | Named function declares an `@Eff` effect that its body never exercises. |
| **`E0628`** | [`ForbiddenBehaviorViolationError`](#failure-model-and-purity) | Function, closure, handler, `defer` (implicit `@no(ctl, panic)`), `sub` `@no(...)` member, or package `no = [...]` entrypoint/export violates a forbidden behavior or effect contract. |

### Declaration Contexts, Control Flow, and Fallible Values

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0701`** | [`ChainedAssignmentProhibitedError`](#record-construction-and-assignments) | Assignment expression nested inside another expression or chained (`a = b = c`). |
| **`E0702`** | [`InvalidWhereItemError`](#block-expressions-and-local-declarations) | Disallowed item kind placed inside a block `where` clause. |
| **`E0703`** | [`IllegalSequentialDeclarationError`](#block-expressions-and-local-declarations) | Sequential declaration placed in a disallowed block or mutual-recursion context. |
| **`E0704`** | [`InvalidSignatureWhereItemError`](#dual-tier-where-invariants) | Disallowed item kind placed inside a function signature `where` clause. |
| **`E0705`** | [`DownwardScopeReferenceError`](#dual-tier-where-invariants) | Signature `where` item references a body-local binding or downward scope. |
| **`E0706`** | [`SignatureTypeNotInSignatureWhereError`](#dual-tier-where-invariants) | Type referenced in a function signature is declared in body `where` rather than signature `where`. |
| **`E0707`** | [`InvalidControlTransferContextError`](#conditional-and-loop-expressions) | `return` or `recur(...)` used outside a valid enclosing function or loop, in non-tail position, or across a `defer`/`derive`/`ctl` boundary. |
| **`E0708`** | [`InvalidMetadataPlacementError`](#declaration-metadata-attributes) | Metadata attribute (`meta[...]`) placed on an unsupported declaration or syntax position. |
| **`E0709`** | [`UnprovedLoopTerminationError`](#conditional-and-loop-expressions) | Loop or recursive call cannot be proved to terminate and omits explicit `@diverge`. |
| **`E0712`** | [`InvalidPropagationOperandError`](#pipeline-and-fallible-operators) | `?` propagation applied to a value that is neither `Option<T>` nor `!<T, E>`. |
| **`E0713`** | [`IncompatiblePropagationTargetError`](#pipeline-and-fallible-operators) | Propagated `?` error or `None` variant is incompatible with the enclosing function's return type. |
| **`E0714`** | [`InvalidFallbackOperandError`](#pipeline-and-fallible-operators) | `??` fallback operator applied to a left-hand operand that is not `Option<T>` (`?T`). |
| **`E0715`** | [`InvalidSafeAccessReceiverError`](#pipeline-and-fallible-operators) | `?.` safe access applied to a receiver that is not `Option<T>`. |
| **`E0720`** | [`UnusedFallibleResultError`](#mandatory-inspection-of-fallible-results-and-must-consume-linear-values) | Fallible `!<T, E>` value discarded without inspection, matching, propagation, or return. |

### Static Computation

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0810`** | [`CallFamilyViolationError`](#disjoint-call-families-and-branch-pruning) | Cross-phase call violation between runtime `fn`, compile-time `meta fn`, and erased `type` families. |
| **`E0811`** | [`CompileTimeBudgetExceededError`](#pure-type-functions-and-result-restrictions) | Compile-time `meta` evaluation exceeded its deterministic step budget or polymorphic-recursion monomorphization exceeded its depth/size limit. |
| **`E0812`** | [`TypeValueReturnProhibitedError`](#pure-type-functions-and-result-restrictions) | Runtime function attempts to return a static `type<T>` value. |
| **`E0813`** | [`ImpureMetaFnError`](#pure-type-functions-and-result-restrictions) | `meta fn` performs effects, accesses mutable outer state, or invokes runtime operations. |
| **`E0814`** | [`StaticValueRequiredError`](#generic-parameters-defaults-and-static-kinds) | Static compile-time value required where a runtime expression was supplied. |
| **`E0815`** | [`InvalidStaticValueError`](#disjoint-call-families-and-branch-pruning) | `meta` result cannot be reified into a valid runtime or static value representation. |
| **`E0816`** | [`RuntimeTypeValueProhibitedError`](#pure-type-functions-and-result-restrictions) | Static `type<T>` value used in a runtime expression or stored in a runtime binding. |
| **`E0817`** | [`ErasedIndexInRuntimeContextError`](#static-refinements-termination-and-static-proof-guarantees) | Erased `type`-level witness or index used in a runtime computational position. |
| **`E0830`** | [`StaticAssertionFailedError`](#pure-type-functions-and-result-restrictions) | `Meta::assert` evaluated to `false` during compile-time evaluation. |
| **`E0831`** | [`StaticEvaluationPanicError`](#pure-type-functions-and-result-restrictions) | Panic raised during compile-time `meta` evaluation. |
| **`E0832`** | [`CompileErrorDiagnostic`](#built-in-foundational-operations) | User-triggered compile error emitted via `Meta::compile_error`. |

### Module Forms and Entry Points

| Code | Diagnostic and defining rule | Trigger |
| :---: | :--- | :--- |
| **`E0902`** | [`MissingDeclarationBodyError`](#named-function-declarations-and-contrast-matrix) | Non-builtin named function or declaration omits its required body. |
| **`E0903`** | [`MissingEntryPointError`](#program-entry-point) | Executable compilation unit defines no `fn main` entry point. |
| **`E0904`** | [`InvalidEntryPointError`](#program-entry-point) | `fn main` has invalid signature, visibility, generics, effects, or modes. |
| **`E0905`** | [`RootUnitExportProhibitedError`](#modules-and-compilation-units) | Executable root compilation unit declares `pub` or `pkg` visibility modifiers. |
| **`E0906`** | [`TopLevelMutableStateProhibitedError`](#modules-and-compilation-units) | Module top level declares `var` or mutable state (`let mut` / `^mut`). |
| **`E0909`** | [`BuiltinSignatureMismatchError`](#named-function-declarations-and-contrast-matrix) | Bodyless `std/*` builtin declaration signature does not match the compiler's registered builtin contract. |
| **`E0910`** | [`ExportedVisibilityLeakError`](#module-imports-and-visibility) | Exported (`pub` or `pkg`) item exposes a less-visible private or `pkg` type or item in its signature. |
| **`E0911`** | [`TargetMismatchError`](#target-scoped-foreign-declarations) | Foreign `use` target path or target-gated standard-library host capability is unavailable for the active compilation target. |
