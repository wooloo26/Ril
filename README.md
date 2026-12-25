# Ril

A language made for my eyes to read and AI to write.

Ril isn't just guardrails for AI—it is a language shaped by personal taste, built to make reading and reviewing code a genuine pleasure.

It focuses on what actually matters and drops the rest. You don't fight lifetimes or pointer syntax. Instead, the compiler stops anything risky—shared mutation, aliasing, side effects, failure, or non-termination—from silently bleeding across boundaries. Every one of them has to show its mark right where you are looking, and the compiler keeps those marks honest. When a design starts getting tangled, the signatures give it away immediately.

## Mutation and aliasing, in plain sight

`let` is deeply immutable. `mut` and `ref` appear at both the signature and the call site, so you can tell what changes without jumping to another file. Clean code reads effortlessly. Shared mutation is still allowed when you truly need it, but the compiler refuses to let it look innocent: `^mut`, `&^mut`, and `&return(...)` light up the signature like a warning sign, so tangled coupling is impossible to miss in review.

```ril
type Counter = .{ var n: int }

-- Clean, local code stays quiet and easy to scan
fn fresh(n: int) -> new Counter {
    Counter.{ n }
}

fn add_from(mut dst: Counter, ref src: Counter) -> () {
    dst.n += src.n
}

-- A smell made visible: shared mutable aliasing is allowed,
-- but the signature turns loud on purpose so review catches it immediately
fn share(^mut c: Counter) &^mut &return(^mut c) -> new [^mut; 1]Counter {
    [^mut c]
}

pub fn demo() -> new (int, int, int) {
    let frozen = fresh(1)
    let next = frozen |> derive(draft) { draft.n += 1 } -- confined edit; `frozen.n` stays 1

    let mut a = fresh(2)
    add_from(mut a, ref next) -- call site shows who mutates and who only reads (a.n == 4)

    let mut alias = share(^mut a) -- the `^mut` mark follows shared mutation everywhere
    alias[0].n += 10 -- a.n == 14
    -- add_from(mut a, ref alias[0]) -- compile error: `alias[0]` aliases `a`

    (frozen.n, next.n, a.n) -- (1, 2, 14)
}
```

## Effects in the signature, handlers in scope

Functions cannot quietly do I/O, touch ambient state, or hijack control flow. Every effect is listed on the signature, and the compiler keeps that list exact—no hidden effects, no stale ones. A function with too many `@` tags is an instant design signal. Dependencies and one-shot resumable control flow (`eff` / `ctl`) are wired in lexically with `with`, right around the code that uses them.

```ril
eff Clock {
    fn now_ms() -> int
}

eff Audit {
    fn log(msg: str) -> ()
}

-- If it isn't in the signature, the function can't do it
fn charge(amount: int) @Clock @Audit -> int {
    let ts = Clock::now_ms()
    Audit::log("ts={ts} amount={amount}")
    amount
}

pub fn run_charge() -> new (int, []str) {
    let mut logs: []str = []
    let paid = with {
        Clock::now_ms = \-> 1700
        Audit::log = \msg -> Array::push(mut logs, msg)
        charge(50)
    }
    (paid, logs)
}
```

## Cleanup and failure, never silent

Nothing runs a hidden destructor when a scope ends. Resources that must be released use `linear type`—the compiler refuses to let them be forgotten—paired with `defer` so cleanup sits right beside acquisition. Fallible results (`!<T, E>`) cannot be silently dropped either.

```ril
sub File {
    pub linear type Handle(sub .{ id: int })

    pub fn open(id: int) -> Handle { Handle::(.{ id: id }) }
    pub fn read_size(ref h: Handle) -> int { h._.id * 64 }
    pub fn close(h: Handle) -> () { let Handle::(.{ id: _ }) = h }
}

pub fn inspect_file(id: int) -> new !<int, str> {
    if id <= 0 {
        Err("invalid id")
    } else {
        let h = File::open(id)
        defer File::close(h) -- guaranteed to run, right where you can see it
        Ok(File::read_size(ref h))
    }
}
```

## Bounds, invariants, and loops you don't have to guess

Value rules live in types (`|>`) and are proved at compile time with zero runtime cost—no hoping an off-by-one bug didn't slip past review. Loops (`recur`) are checked to terminate by default; if a loop is meant to run forever, it has to say `recur @diverge` out loud.

```ril
pub type Port(1..=65535)

-- `n` is proved to stay in bounds; `xs[i]` needs no runtime check
pub fn sum_prefix(xs: []int, n |> 0..=Len<xs>) -> int {
    recur 0..n as i, 0 as acc {
        recur(i + 1, acc + xs[i])
    } else {
        acc
    }
}

pub fn default_port() -> Port {
    Port::(8080)
}
```

## Clear boundaries everywhere else

Compile-time execution is written directly as `meta`, not hidden behind macros. Helper definitions can sit below the main logic with `where`, so code reads top-down. And when a module or function needs stricter guarantees, `@no(gc)`, `@no(io)`, or `@no(panic)` puts that boundary right in the code.

---

See [`doc/SPEC.md`](doc/SPEC.md) for the language specification and [`doc/PARADIGMS.md`](doc/PARADIGMS.md) for programming paradigms.
