# Learn Weir

Weir is a systems language built on one idea: **what code may do is a capability it is handed, and the code that hands it over decides what doing it means.** Printing, errors, allocation, suspension, threads and panics are all *effects*. A function's signature lists the effects it uses. A *handler* installed around a call decides what each one does. The checker rejects, before anything runs, programs that leak a linear resource, race, resume a continuation twice or allocate where they promised not to. (A *linear* value, lesson 8, must be consumed on every path. A value with an ordinary destructor can still leak through a cycle of `Rc` or `Arc` handles: memory only, as in Rust.)

Each lesson below is a complete program in the surface language (`.weir`) and its exact output. Install `weir` (README.md, "Install"), save a program as `main.weir` and run `weir run main.weir`; change it, and run it again. A block headed by a file name (`util.weir`) is a module saved beside it under that name. A program whose output block starts with `test …` lines has `#[test]` functions and no `main`: run it with `weir test main.weir`. (In the browser playground, each program opens in the editor.) A block marked *unchecked* is what the program does when the checker is skipped (`weir run --unchecked main.weir`; the playground's **Unchecked** box): the bug the rejection prevents, caught by the interpreter's run-time monitor. `tests/examples.rs` checks that every output here is still what Weir prints. If you know Rust, `docs/coming-from-rust.md` lists what differs, one short program per point.

**Contents.** The lessons read in order, and a later one may lean on an earlier one. By subject (the numbers are fixed, since other documents cite them):

| part | lessons |
|---|---|
| Everyday | 1 Hello, Weir · 2 Structs, enums and methods · 3 Effects and handlers · 4 Handler state · 5 Errors · 7 Cleanup on every path · 12 Integers, buffers and facts · 16 Traits, generics and closures · 18 Modules and packages · 21 The standard library · 22 Text · 23 Closures and iterators · 24 Files and the process |
| The mechanism | 6 Control kinds · 8 Linear values · 9 Continuations and suspension · 10 Memory is an effect · 11 Regions · 17 Checked once, and the tools that show it |
| Systems | 13 Real-time code · 14 Threads without data races · 15 Tasks and executors · 19 Foreign code · 20 One server, two runtimes |
| Guides | 25 Searching for bugs · 26 Searching storage for bugs · 27 Durable functions · 28 Writing a library · `docs/coming-from-rust.md` |

**Fifteen-minute path.** Five lessons show what is different about Weir:

- Lesson 1: a program, its output, and the trace the other lessons read.
- Lesson 3: an effect is declared, a function asks for it in its row, and the handler around the call decides what it does.
- Lesson 5: an error is an effect too, so `?` needs no special return type, and a handler turns it back into a value.
- Lesson 8: a linear value must be consumed on every path, so "committed or rolled back" is checked before the program runs.
- Lesson 25: the same server code runs in a simulated network, and `weir explore` searches its faults for the history that breaks it.

## 1. Hello, Weir

A program is a `main` function. Weir has no ambient I/O: nothing prints unless a capability says so. `Stdout` is one. Whatever starts the program supplies it, and `main` asks for it after `with`:

```weir
fn main() with Stdout {
    Stdout.write("Hello, world!\n")
}
```

```text
Hello, world!
outcome: value ()
trace:
```

`weir run main.weir` checks the program and interprets it. It prints what the program wrote, then two lines of its own: the value `main` returned, and the run's *trace*. `weir build main.weir -o hello && ./hello` compiles the program to a native executable (this needs clang), which prints `Hello, world!` and nothing else.

The trace is how the lessons show what a program did. `event(…)` appends a message to it and needs no capability: it is for learning and testing, not for a program's output. The next program writes nothing to `Stdout`, and its trace says what ran, and in what order:

```weir
fn double(x: Int) -> Int with Panic {
    x * 2
}

fn main() -> Int with Panic {
    event("hello");
    for _ in 0..2 {
        event("for");
    }
    let n = 0;
    while n < 2 {
        event("while");
        n += 1;
    }
    double(21)
}
```

```text
outcome: value 42
trace: hello, for, for, while, while
```

The syntax is Rust-like: `let`, blocks whose last expression is their value, `if`/`else`, `loop`, `while`, `for i in a..b` and `a..=b`. Locals are mutable without `mut`.

Try it: `Int` is a 64-bit signed integer with `/` and `%`. A literal divisor is provably nonzero, so `7 / 2` is accepted. A divisor the checker cannot prove nonzero is rejected, because a division with no `Panic` in the row must not trap:

```weir
fn half(a: Int, b: Int) -> Int {
    a / b
}

fn main() -> Int {
    half(7, 2)
}
```

```text
error[R-OverflowFact]: `/` may overflow or divide by zero
 --> main.weir:2:5
  |
2 |     a / b
  |     ^^^^^
  = no fact makes `b` nonzero; put `Panic` in the row to trap instead, use a wrapping or `checked_`
    form, or establish it with a dominating `if`
help: add `Panic` to the row of `half`
  |
1 | fn half(a: Int, b: Int) -> Int with Panic {
  |                                +++++++++++
```

Put `Panic` in the row (`fn half(a: Int, b: Int) -> Int with Panic`) and the division traps instead of needing the proof. Every error names its rule (`R-OverflowFact` here: arithmetic with no `Panic` to trap through needs a fact that proves it safe). `S-` rules belong to the surface language; `R-` and `W-` rules belong to the checker of Core W, the explicit language every surface program elaborates to.

The lessons that follow quote a diagnostic inside a sentence by the one line `weir check --format short` prints for it, `main.weir:line:col: error[R-Rule]: message`, written ``error[R-Rule]: message`` (at `main.weir:line:col`); `weir check` itself prints each as above.

## 2. Structs, enums and methods

`struct` and `enum` declare data, `impl` attaches methods, and `match` takes a value apart. `: copy` makes a type copyable, as Rust's `Copy` does; without it a value moves.

```weir
struct Size: copy {
    w: Int,
    h: Int,
}

impl Size {
    fn area(&self) -> Int with Panic {
        self.w * self.h
    }

    fn grow(&mut self, by: Int) with Panic {
        self.w += by;
        self.h += by;
    }
}

enum Shape: copy {
    Square(Int),
    Rect(Size),
    Empty,
}

fn area(s: Shape) -> Int with Panic {
    match s {
        Square(side) => side * side,
        Rect(Size { w, h: 1 }) => w,
        Rect(size) => size.area(),
        Empty => 0,
    }
}

fn main() -> Int with Panic {
    let w = 2;
    let size = Size { w, h: 3 };
    size.grow(1); // now 3 by 4
    area(Rect(size))
}
```

```text
outcome: value 12
trace:
```

A method takes `self`, `&self` or `&mut self`, and `size.grow(1)` borrows `size` as the method asks. `Size { w, h: 3 }` sets field `w` from the local `w`, as Rust's field shorthand does. Patterns nest (`Some(Ok(0))`), match integer and byte literals (`-1`, `b'x'`), and combine with `|`; a value `_` skips is dropped at the end of its arm, as a binder's is. A struct pattern names fields the same way: `Size { w, h: 1 }` matches a size one high and binds its width to `w`, and `Size { w, .. }` binds `w` whatever the other fields hold; it names every field or ends with `..`. A byte string is matched by its literal or by its shape, in one `match`: `b"oct" => …`, `[b'*', rest @ ..] => …` (a `*` then the rest, bound as a view), `[] => …` (reference §4.2). The prelude declares `Option<T>` (`Some`, `None`) and `Result<T, E>` (`Ok`, `Err`), with Rust's everyday methods and no `use`: `o.is_some()`, `o.is_none()`, `o.take()` (the value out, `None` left in place), `o.replace(v)`, `o.unwrap_or(d)`, `o.ok_or(e)`, `r.is_ok()`, `r.is_err()`, `r.ok()`, `r.err()`, `r.unwrap_or(d)`; `unwrap()` and `expect(m)` panic on `None` or `Err`, through the `Panic` of lesson 1. The combinators that take a closure (`o.map(|x| …)`, `and_then`, `or_else`, `unwrap_or_else`, `filter`, `is_some_and`, and `r.map_err(|e| …)`, `is_ok_and`, …) come in lesson 23, with closures.

Try it: delete the `Empty => 0,` arm. A `match` must cover every variant.

An arm can test more than a shape. `if` after a pattern is a guard: the arm runs when the pattern matches and the guard is `true`, and otherwise matching goes on with the next arm. `b'0'..=b'9'` matches a range, ends included, and `0..10` one that stops before `10`; both work on integers, bytes and chars. `x @ p` binds the value `p` matched to `x`.

```weir
fn class(c: u8) -> Int {
    match c {
        b'0'..=b'9' => 0,
        b'a'..=b'z' | b'A'..=b'Z' => 1,
        _ => 2,
    }
}

fn bucket(n: u8) -> Int {
    match n {
        0..10 => 1,
        x @ 10..=99 if x % 2 == 0 => 2,
        10..=99 => 3,
        100..=255 => 4,
    }
}

fn big(o: Option<Int>) -> Int {
    match o {
        Some(n) if n > 9 => n,
        Some(_) => 0,
        None => -1,
    }
}

fn main() -> Int with Panic {
    let classes = class(b'7') + class(b'q') * 10 + class(b'#') * 100;
    let buckets = bucket(5) + bucket(42) * 10 + bucket(43) * 100 + bucket(200) * 1000;
    big(Some(12)) * 1000000 + big(Some(3)) * 1000 + buckets * 1000 + classes
}
```

```text
outcome: value 16321210
trace:
```

A guarded arm covers nothing, so `bucket` still needs the plain `10..=99` arm; the ranges together cover every `u8`, so it needs no `_`. Inside a guard a binder reads its part without taking it: a `copy` part is its value, as `n` is here, and any other part is a `&T`, so the value moves into the binder only when its arm is taken.

When only one pattern matters, three forms say so, each a `match` in other words. `if let pattern = e { … } else { … }` runs its block when `e` matches; `while let pattern = e { … }` loops for as long as it does; `let pattern = e else { … };` binds the pattern's names for the rest of the block, and its `else` must leave it (`return`, `break`, `continue`, or an op that never comes back).

```weir
enum Shape: copy {
    Square(Int),
    Rect { w: Int, h: Int },
    Empty,
}

fn width(s: Shape) -> Int {
    if let Rect { w, .. } = s { w } else if let Square(side) = s { side } else { 0 }
}

fn square_side(s: Shape) -> Int {
    let Square(side) = s else {
        event("not a square");
        return 0;
    };
    side
}

fn main() -> Int {
    let next = Some(3);
    let sum = 0;
    while let Some(n) = next {
        sum +%= n;
        next = if n > 1 { Some(n -% 1) } else { None };
    }
    let rect = Rect { w: 10, h: 2 };
    sum +% width(rect) +% width(Square(20)) +% square_side(Square(100)) +% square_side(Empty)
}
```

```text
outcome: value 136
trace: not a square
```

`e` is moved or borrowed as a `match` on it would be, whichever way the test goes: `Shape` is `copy` here, and a value that is not is tested through a borrow, `if let Rect { w, .. } = &s`, when it is needed afterwards. `Rect` here names its fields, as Rust's struct-like variants do: it is built and matched by them, in any order, where `Square` has one that needs no name.

A field may have a default, written after its type. A literal that leaves the field out takes the default, and one that gives the field takes what it gives; a field without a default is still given in every literal. `..base`, last in the braces, takes the fields not given from another value of the struct instead.

```weir
struct Retry: copy {
    times: Int = 3,
    backoff_ms: Int = 100,
    label: Str = "fetch",
}

fn main() -> Int with Panic {
    let plain = Retry {};
    let patient = Retry { times: 10, ..plain };
    let slow = Retry { backoff_ms: 200, label: "slow", ..patient };
    event(plain.label);
    event(slow.label);
    plain.times * patient.backoff_ms + slow.times
}
```

```text
outcome: value 310
trace: fetch, slow
```

A default is a constant: it is computed once, as the program compiles, in the struct's own module, so it may call that module's functions (`times: Int = limit(2)`) but holds nothing that allocates (`Box`, `String`), and `Retry {}` copies the computed values. It changes nothing about who may build the struct: in another module a literal still needs every field `pub` (lesson 18).

## 3. Effects and handlers

An `effect` declares operations; a `handler` implements them. A function lists the effects it needs after `with`; that list is its *row*. `with H { … }` installs handler `H` for the block, and every operation inside binds to the innermost handler of its effect. `Alloc` is chosen by region instead: a value goes to the innermost allocator serving the region its type names (lesson 13).

```weir
effect Console {
    fn print(m: Str);
}

handler Screen for Console {
    fn print(m: Str) {
        event(m)
    }
}

handler Mute for Console {
    fn print(_) {
        ()
    }
}

fn greet() with Console {
    print("hello");
}

fn main() {
    with Screen { greet() };
    with Mute;
    greet();
}
```

```text
outcome: value ()
trace: hello
```

`greet` runs twice, unchanged; only the first run prints, because the handler around each call chose what `print` does. A row names the effect, `Console`; the body performs its operation, `print`. A clause's parameters have the types the effect declared, so a clause may leave them unwritten: `Mute`, which never reads its parameter, writes only `_`; `Screen` writes `m: Str`, and a written type is checked.

The braces around the first call end `Screen` there. The semicolon after `Mute` puts the rest of the block under `Mute`, just as if you had written `with Mute { greet(); }`. A second `greet();` below the first muted call would be silent too.

Try it: remove `with Console` from `greet`. A function may only perform what its row lists:

```weir
effect Console {
    fn print(m: Str);
}

fn greet() {
    print("hello");
}

fn main() {
    greet()
}
```

```text
error[S-Cap]: no capability in scope provides op `print`
 --> main.weir:6:5
  |
6 |     print("hello");
  |     ^^^^^^^^^^^^^^
help: add `Console` to the row of `greet`
  |
5 | fn greet() with Console {
  |            +++++++++++++
```

Each effect in a row is also a parameter. The caller hands the callee a *capability*: a value of that effect, the handler instance that answers its operations, which Weir passes for you. The row is the type and the capability is the argument, as `Int` and `3` are for `x: Int`. A capability can also be used by name. In `greet` it is named after its effect, so `Console.print("hello")` is the explicit form of `print("hello")`. At a `with`, `with s = Screen { … }` names it `s`, and `s.print("x")` or `greet[s]()` uses it explicitly.

## 4. Handler state

A handler can have fields, set by the arguments of its `with` and reached through `self`. The state lives as long as the `with` block.

```weir
effect Counter {
    fn tick() -> Int;
}

handler Count(mut n: Int) for Counter with Panic {
    fn tick() {
        self.n += 1;
        self.n
    }
}

fn three() -> Int with Counter {
    tick();
    tick();
    tick()
}

fn main() -> Int with Panic {
    with Count(0) { three() }
}
```

```text
outcome: value 3
trace:
```

The state ends with the `with` block, so a value that must outlive it lives outside. A field may be a borrow: `Tally` counts into a local of `main`, which reads the count once the block has ended. (The other way is an operation that answers the state, `fn count() -> Int`, called before the block ends.)

```weir
effect Log {
    fn note(m: Str);
}

handler Tally(mut n: &mut Int) for Log {
    fn note(m: Str) {
        event(m);
        *self.n +%= 1;
    }
}

fn work() with Log {
    note("open");
    note("write");
    note("close");
}

fn main() -> Int {
    let notes = 0;
    with Tally(&mut notes) { work() };
    notes
}
```

```text
outcome: value 3
trace: open, write, close
```

## 5. Errors

`Throw<E>` is the prelude's effect for errors of any type `E`. Its one operation, `throw`, is declared `raise`: it never returns to the code that threw. The rest of the `with` body is skipped, the handler runs, and its value becomes the value of the whole `with`. `e?` on a `Result` unwraps `Ok` and throws the `Err` through the `Throw<E>` in scope.

```weir
enum AgeError: copy {
    Negative,
    TooOld,
}

fn parse_age(n: Int) -> Result<Int, AgeError> {
    if n < 0 { Err(Negative) } else if n > 150 { Err(TooOld) } else { Ok(n) }
}

fn check_both(a: Int, b: Int) with Throw<AgeError> {
    parse_age(a)?;
    parse_age(b)?;
}

handler Catch for Throw<AgeError> -> Result<Unit, AgeError> {
    fn throw(e: AgeError) {
        Err(e)
    }
}

fn describe(r: Result<Unit, AgeError>) -> Str {
    match r {
        Ok(_) => "both ages are valid",
        Err(Negative) => "an age is negative",
        Err(TooOld) => "an age is too large",
    }
}

fn main() {
    let good = with Catch { Ok(check_both(30, 40)) };
    let bad = with Catch { Ok(check_both(30, 200)) };
    event(describe(good));
    event(describe(bad));
}
```

```text
outcome: value ()
trace: both ages are valid, an age is too large
```

`check_both` says what may go wrong in its row, and its body has no error plumbing. `Catch` turns the throw back into a value: `-> Result<Unit, AgeError>` declares the value its clauses and `with` blocks give. In `bad`, `parse_age(200)?` throws and `check_both` stops there. Nothing catches a `Throw<AgeError>` that is not handled, so a `main` that drops `with Catch` and puts `Throw<AgeError>` in its own row is rejected: ``error[W-Root]: the root supplies no handler for `Throw<AgeError>` `` (`W-Root`: `main`'s row names only what the root supplies).

`Catch` is written out here to show what a handler is; std has one for every error type that borrows nothing. With `use std::result::{catch};`, `catch(|| check_both(30, 200))` runs the closure with a `Throw<AgeError>` and answers the same `Result<Unit, AgeError>`. Its handler is `shared`, one whose clauses may be entered from more than one thread (lesson 14), so the closure may also perform on a handler such as `Fs`, whose waits may move the task to another thread: the row that carries the `Throw<E>` there declares it `Throw<E> portable`, usable from whichever thread the task is on (lesson 15). A handler of your own in that place is declared `shared` too (`handler Catch: shared for Throw<AgeError> -> …`).

In a function whose result type is a `Result`, `?` returns the `Err` instead of throwing it, as in Rust: `fn both(a: Int, b: Int) -> Result<Unit, AgeError> { parse_age(a)?; parse_age(b)?; Ok(()) }` needs no `Throw<AgeError>`, and its caller matches on what it returns. The result type decides, never which handlers are in scope, so a reader sees from the signature which one a `?` does. The early return is an error exit: what needs destroying is destroyed, and a linear value whose type names a canonical abort consumer (lesson 8) is consumed by it, as on an abort.

An `Option` has no error to pass on, and in a function that does not return an `Option`, its empty case usually has an answer of its own: `o ?? d` gives `o`'s value, or `d` when `o` is `None`. `d` is evaluated only then, and it may leave instead of giving a value: `let age = known ?? return Err(Negative);`, or `?? continue` in a loop. A missing value with no sensible default stays an error to report, `o.ok_or(e)?`.

Where an `Err` can only mean a bug, `parse_age(n).expect("a checked age")` answers the value and panics on an `Err`, with `Panic` in the row. As in Rust, the halt shows the error after the message, by its `Debug` text: `a checked age: TooOld`. So the error type needs a `Debug` impl, which `use std::debug::{Debug, DeriveDebug};` and `impl Debug for AgeError = DeriveDebug;` give it; without one the call is ``error[R-Canon]: no canonical handler of `std::debug::Debug<AgeError>` serves …``. `unwrap()` says ``called `Result::unwrap()` on an `Err` value: TooOld``.

A function that calls code with errors of several types reports one type of its own, an enum with a variant per source. Writing `from` before such a variant makes it a *conversion variant*: in a function returning `Result<_, FormError>`, `parse_age(age)?` returns `Err(FormError::Age(e))`; where it throws and no `Throw<AgeError>` is in scope, it wraps the error as `FormError::Age(e)` and throws it through the `Throw<FormError>` that is. `from` says once, on the enum, what Rust's `#[from]` says, and no `map_err` restates it at each call. Without the two `from`s, each `?` is an error, ``error[S-Cap]: no `Throw<AgeError>` capability in scope`` for the first and the same of `Throw<NameError>` for the second.

```weir
use std::result::{catch};

enum AgeError: copy {
    Negative,
    TooOld,
}

enum NameError: copy {
    Blank,
}

enum FormError: copy {
    from Age(AgeError),
    from Name(NameError),
}

fn parse_age(n: Int) -> Result<Int, AgeError> {
    if n < 0 { Err(Negative) } else if n > 150 { Err(TooOld) } else { Ok(n) }
}

fn parse_name(len: Int) -> Result<Int, NameError> {
    if len == 0 { Err(Blank) } else { Ok(len) }
}

fn check_form(age: Int, name_len: Int) with Throw<FormError> {
    parse_age(age)?;
    parse_name(name_len)?;
}

fn describe(r: Result<Unit, FormError>) -> Str {
    match r {
        Ok(_) => "the form is valid",
        Err(Age(_)) => "the age is wrong",
        Err(Name(Blank)) => "the name is blank",
    }
}

fn main() {
    event(describe(catch(|| check_form(30, 4))));
    event(describe(catch(|| check_form(30, 0))));
    event(describe(catch(|| check_form(200, 4))));
}
```

```text
outcome: value ()
trace: the form is valid, the name is blank, the age is wrong
```

## 6. Control kinds

Every operation declares how its handler may treat the code that performed it, its *control kind*:

| kind | the handler may | for the caller |
|---|---|---|
| `tail` (the default) | return a value to the caller | an ordinary call |
| `fallible` | return a value, or `abort(v)`: leave the whole `with` with `v` | abort edge |
| `raise` | never return; the `with` gives the clause's value | abort edge |
| `terminal` | never return; halt the process, no cleanup | |
| `linear` | capture the rest of the computation as a continuation and resume it exactly once | suspends |
| `once` | resume the continuation or cancel it | suspends, abort edge |

A handler may implement an operation at a stricter kind: a `fallible` operation by a `tail` clause, which always returns. Callers are checked against the kind of the handler in scope.

```weir
effect Config {
    fallible fn get(key: Str) -> Int;
}

handler Defaults for Config {
    tail fn get(_: Str) {
        8080
    }
}

handler Strict for Config {
    fn get(_: Str) {
        event("missing key");
        abort(0)
    }
}

fn port() -> Int with Config {
    let p = get("port");
    event("got a port");
    p
}

fn main() -> Int {
    with Strict { port() };
    with Defaults { port() }
}
```

```text
outcome: value 8080
trace: missing key, got a port
```

Under `Strict`, `get` aborts: `got a port` is not printed and that `with` gives `0`. Under `Defaults`, `get` returns. An *abort edge* is any point where control may leave a block without finishing it. The next two lessons are about what must happen to live values there.

## 7. Cleanup on every path

A struct may have a `drop` block, its destructor. Weir runs it where the value's scope ends, and also when an abort unwinds through that scope.

```weir
struct File {} drop {
    event("file closed")
}

fn read(_: &File, fail: Bool) with Throw {
    if fail { throw("read failed") }
    event("read ok");
}

handler Report for Throw {
    fn throw(m: Str) {
        event(m)
    }
}

fn main() {
    with Report {
        let f = File {};
        read(&f, false);
    };
    with Report {
        let f = File {};
        read(&f, true);
        event("never printed");
    };
}
```

```text
outcome: value ()
trace: read ok, file closed, file closed, read failed
```

The second `file closed` happens during the unwind, before `Report`'s clause runs. `weir elaborate main.weir` (the playground's **Core W** button) shows the explicit `destroy f` and the `on_abort { destroy f }` guard the surface language inserted.

## 8. Linear values

A `linear` type has no destructor to fall back on: every value must be consumed on every path, aborts included. That is how Weir makes "a transaction is committed or rolled back" a compile-time fact. A process halt is not a path: when a `terminal` operation (lesson 6) stops the process, as a panic that reaches the root's `Panic` does, nothing unwinds and no cleanup runs, neither a consumer nor a destructor. `Exit.exit(code)` is a path (lesson 24): it unwinds `main` and runs every guard on the way.

```weir
#[on_abort = rollback]
struct Tx: linear {}

fn begin() -> Tx {
    event("begin");
    Tx {}
}

fn commit(tx: Tx) {
    event("commit");
    discard tx
}

fn rollback(tx: Tx) {
    event("rollback");
    discard tx
}

fn charge(amount: Int) with Throw {
    if amount > 100 { throw("insufficient funds") }
}

handler Declined for Throw {
    fn throw(m: Str) {
        event(m)
    }
}

fn pay(amount: Int) {
    with Declined;
    let tx = begin();
    charge(amount);
    commit(tx);
}

fn main() {
    pay(5);
    pay(500);
}
```

```text
outcome: value ()
trace: begin, commit, begin, rollback, insufficient funds
```

`discard` consumes a linear value. `#[on_abort = rollback]` names `Tx`'s *canonical abort consumer*: when an abort leaves `pay` while `tx` is open, `rollback` consumes it, as a destructor would run for a value that has one. `weir elaborate main.weir` (the playground's **Core W** button) shows the guard this adds, `charge(amount) on_abort tx`. The attribute covers aborts only: on the normal path the program still decides between `commit` and `rollback`.

To clean up another way at one point, write the guard yourself: `e on_abort { … }` runs its block if `e` aborts, and there it replaces the canonical consumer for the values it consumes. Try it: replace `charge(amount);` with `charge(amount) on_abort { event("declined"); rollback(tx) };`.

Then delete the `#[on_abort = rollback]` line and your guard. `Tx` now has no cleanup the compiler may pick, `charge` may throw while `tx` is open, and the checker says so: ``error[R-Edge]: `charge` may abort, and linear value `tx: Tx` is live and unguarded`` (R-Edge checks what is live at each point where control may leave).

Or commit on only one branch: replace `commit(tx);` with `if amount > 0 { commit(tx) }`. That is ``error[R-Linear]: `tx: Tx` is consumed on only one of the paths that join here``.

## 9. Continuations and suspension

A `linear` or `once` clause receives the rest of the computation as a continuation, `cont k`. `resume k(v)` continues it with `v` as the operation's result. One effect can drive a producer the way a generator does, and swapping the handler changes the consumer without touching the producer:

```weir
effect Words {
    linear fn yield(w: Str);
}

fn colors() with Words {
    yield("red");
    yield("green");
    yield("blue");
}

handler PrintAll for Words {
    fn yield(w: Str) cont k {
        event(w);
        resume k(())
    }
}

handler SkipFirst(mut skipped: Bool) for Words {
    fn yield(w: Str) cont k {
        if self.skipped { event(w) }
        self.skipped = true;
        resume k(())
    }
}

fn main() {
    with PrintAll { colors() };
    with SkipFirst(false) { colors() };
}
```

```text
outcome: value ()
trace: red, green, blue, green, blue
```

`colors` runs to the end under both handlers; `SkipFirst` resumes it after `red` without printing.

A `once` continuation may instead be cancelled: `cancel k` unwinds the suspended computation, running its destructors and guards, and the clause goes on.

```weir
struct Conn {} drop {
    event("connection closed")
}

effect Steps {
    once fn next();
}

fn worker() with Steps {
    let _c = Conn {};
    loop {
        event("work");
        next();
    }
}

handler Limit(mut left: Int) for Steps with Panic {
    fn next() cont k {
        if self.left > 0 {
            self.left -= 1;
            resume k(())
        } else {
            cancel k;
            event("cancelled")
        }
    }
}

fn main() with Panic {
    with Limit(2) { worker() }
}
```

```text
outcome: value ()
trace: work, work, work, connection closed, cancelled
```

`worker` loops forever; the handler decides when it stops. Cancelling it closes the connection `worker` held.

Continuations are one-shot. `resume` consumes `k`, so a clause that resumes it twice is rejected: ``error[W-Move]: use of moved value `k` ``.

A clause need not resume at once: it can store the continuation and resume it later. That is all an async runtime is. Here a scheduler parks a task in a queue and wakes it in its `finally` block, which runs when the `with` body is done. `Queue<Unit, once>` is the prelude's queue of continuations, here `once` ones that resume with a `Unit`: `queue()` makes an empty one, and `push` and `pop` move a continuation in and out. They are `std::sched`'s, the home of the built-ins executors are written with, so the program imports them; `weir doc --std` documents each.

```weir
use std::sched::{drop_empty, pop, push, queue};

effect Task {
    once fn park();
}

handler Scheduler(mut q: Queue<Unit, once>) for Task {
    fn park() cont k {
        event("parked");
        push(self.q, k)
    }
    finally {
        event("waking the task");
        let k = pop(self.q);
        resume k(());
        drop_empty(self.q)
    }
}

fn main() {
    with Scheduler(queue()) {
        event("task: start");
        park();
        event("task: resumed")
    }
}
```

```text
outcome: value ()
trace: task: start, parked, waking the task, task: resumed
```

The task is ordinary straight-line code: there are no futures, no `async` keyword and no colouring. The queue is linear too, so the scheduler cannot lose a parked task: `drop_empty` consumes the queue, and only an empty one.

## 10. Memory is an effect

`new` allocates through the `Alloc` capability in scope, and the result is a `Box<T>`. Destroying a box frees it, which needs `Free`. An `Alloc` is also a `Free`: whatever hands out storage takes it back, so `main` needs only `Alloc`.

```weir
struct Node {
    v: Int,
}

fn make(v: Int) -> Box<Node> with Alloc {
    new Node { v }
}

fn main() -> Int with Alloc {
    let n = make(42);
    n.v
}
```

```text
outcome: value 42
trace:
```

Try it: change `main`'s row to `with Free`. `main` can still destroy `n`, but `make(42)` needs an allocator: ``error[S-Cap]: no `Alloc` capability in scope, which `make` needs`` (at `main.weir:10:13`). `Free` alone is for code that only reclaims.

`arena()` creates a scratch region; `with scratch { … }`, or `with scratch;` for the rest of the block, makes it the place `new` allocates. `make` is unchanged: `Box<Node>` means a box in the caller's region. A box in an arena is freed with the arena, so no `Free` is needed, and the checker rejects any value that would outlive its region (R-Escape, the rule that nothing outlives what it points into).

```weir
struct Node {
    v: Int,
}

fn make(v: Int) -> Box<Node> with Alloc {
    new Node { v }
}

fn main() -> Int with Panic, Alloc {
    let scratch = arena();
    with scratch {
        let a = make(1);
        let b = make(2);
        a.v + b.v
    }
}
```

```text
outcome: value 3
trace:
```

Since allocation is an operation, a handler can give it a policy. `Quota(n)` allows `n` allocations and makes the next one fail; it serves the region of the `Alloc` it wraps (`for Alloc in up`). `Alloc` has three operations: `alloc` takes a `Layout`, the size and alignment asked for, and answers a `Mem`, a block of storage; `free` and `resize` take a block back or change its size (lesson 13 writes an allocator out):

```weir
struct Node {
    v: Int,
}

handler Quota(mut left: Int) for Alloc in up with Panic, up: Alloc {
    fallible fn alloc(l: Layout) {
        if self.left == 0 {
            event("out of memory");
            abort(())
        } else {
            self.left -= 1;
            up.alloc(l)
        }
    }
    fn free(p: Mem) {
        up.free(p)
    }
    fn resize(p: &mut Mem, l: Layout) {
        up.resize(p, l)
    }
}

fn three_nodes() with Alloc {
    new Node { v: 1 };
    new Node { v: 2 };
    new Node { v: 3 };
    event("allocated three nodes");
}

fn main() with Panic, Alloc {
    let scratch = arena();
    with scratch;
    with Quota(3) { three_nodes() };
    with Quota(2) { three_nodes() };
}
```

```text
outcome: value ()
trace: allocated three nodes, out of memory
```

`three_nodes` asks for three nodes; under `Quota(2)` the third `new` aborts, and the `with` ends there.

## 11. Regions

A region is where boxes live. Every `Box<T>` has one: `Box<T> in r` is a box in region `r`, and `Box<T>` alone is a box in the caller's region. A function can take a region parameter, `<r>`, and an allocator serving it, `with Alloc in r`. Then the caller chooses where the result goes. `compile` below parses into its own scratch arena and returns only the result, in the caller's region `r`:

```weir
struct Ast {
    nodes: Int,
}

struct Ir {
    ops: Int,
}

fn parse<s>(src: Int) -> Box<Ast> in s with Panic, Alloc in s {
    event("parse");
    new Ast { nodes: src + 1 }
}

fn compile<r>(src: Int) -> Box<Ir> in r with Panic, Alloc in r {
    let scratch = arena();
    let ast = with scratch { parse(src) };
    event("emit");
    new Ir { ops: ast.nodes * 10 }
}

fn main() -> Int with Panic, Alloc {
    let out = arena();
    let ir = with out { compile(4) };
    ir.ops
}
```

```text
outcome: value 50
trace: parse, emit
```

`main` picks `out`, so `r` is `out` and `ir` is a box in `out`. Inside `compile`, `with scratch { parse(src) }` makes `s` be `scratch`. `arena()` takes its backing allocator from the `Alloc` in scope, here the one serving `r`. The `new Ir` outside the `with` allocates through it, in `r`. `scratch` and the `Ast` in it are released when `compile` returns.

Try it: allocate the result in the scratch arena as well. The box would outlive its region, which is R-Escape:

```weir
struct Ast {
    nodes: Int,
}

struct Ir {
    ops: Int,
}

fn parse<s>(src: Int) -> Box<Ast> in s with Panic, Alloc in s {
    event("parse");
    new Ast { nodes: src + 1 }
}

fn compile<r>(src: Int) -> Box<Ir> in r with Panic, Alloc in r {
    let scratch = arena();
    let ast = with scratch { parse(src) };
    event("emit");
    let ir = with scratch { new Ir { ops: ast.nodes * 10 } };
    ir
}

fn main() -> Int with Panic, Alloc {
    let out = arena();
    let ir = with out { compile(4) };
    ir.ops
}
```

```text
error[R-Escape]: a value of type `Box<Ir> in scratch` mentions region `scratch`, which ends with
                 this block
  --> main.weir:20:1
   |
20 | }
   | ^
note: region `scratch` ends here
  --> main.weir:20:1
   |
20 | }
   | ^
```

The region is part of the box's type, so the checker sees `Box<Ir> in scratch` where `Box<Ir> in r` was promised. With `weir run --unchecked main.weir` the program runs anyway, and the dynamic monitor catches `scratch` being released under a live box:

```text unchecked
violation[region-liveness]: a region is released while an owned allocation in it is live at 20:1
trace: parse, emit
```

A plain `arena()` releases everything at once and runs no code while doing it. Some values need code to run: a `File` whose `drop` closes it. `alloc_ref(t, v)` stores `v` in region `t` and returns a `Ref<T> in t`, a reference that is valid as long as `t` is. `tracked_arena()` is an arena that keeps a list of what it stores. Its type, `Tracked<File>`, names that list, and destroying it runs every destructor on the list, newest first:

```weir
struct File {
    fd: Int,
    name: Str,
} drop {
    event(self.name)
}

fn fd<r>(f: Ref<File> in r) -> Int {
    f.fd
}

fn close_all(t: Tracked<File>) {
    event("closing");
    destroy t
}

fn main() -> Int with Panic, Alloc {
    let t = tracked_arena();
    let a = alloc_ref(t, File { fd: 3, name: "close a" });
    let b = alloc_ref(t, File { fd: 4, name: "close b" });
    let sum = fd(a) + fd(b);
    close_all(t);
    event("done");
    sum
}
```

```text
outcome: value 7
trace: closing, close b, close a, done
```

A `Tracked` parameter must list what its owner stores. Change `close_all`'s parameter to a bare `Tracked` and the call is rejected: ``error[W-Type]: expected `Tracked`, found `Tracked<File>` `` (at `main.weir:22:15`). The bare type promises no destructors, and `close_all` would release both files without closing them.

Release runs the destructors one at a time, so a destructor may not read another value of the same arena, which may already be gone: not through a `Ref` to it, nor through a borrow of it that the value holds. Storing into `t` a borrow of a value of `t` where a destructor may read it, `alloc_ref(t, Note { file: &*a })` or `n.file = &*a` later, is ``error[R-RegionRef]``, whichever of the two was allocated first. Borrow what lives outside the arena instead, a local declared before it.

Try it: use a plain arena, `arena()` in `main` and `t: Arena` in `close_all`. An arena does not run destructors, so it refuses a value that has one:

```weir
struct File {
    fd: Int,
    name: Str,
} drop {
    event(self.name)
}

fn fd<r>(f: Ref<File> in r) -> Int {
    f.fd
}

fn close_all(t: Arena) {
    event("closing");
    destroy t
}

fn main() -> Int with Panic, Alloc {
    let t = arena();
    let a = alloc_ref(t, File { fd: 3, name: "close a" });
    let b = alloc_ref(t, File { fd: 4, name: "close b" });
    let sum = fd(a) + fd(b);
    close_all(t);
    event("done");
    sum
}
```

```text
error[R-RegionRef]: arena `t` runs no destructors and frees no boxes, and `File` must be destroyed
                    (use `tracked_arena`, or `leak_ref` for a `forget` type)
  --> main.weir:19:13
   |
19 |     let a = alloc_ref(t, File { fd: 3, name: "close a" });
   |             ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^

error[R-RegionRef]: arena `t` runs no destructors and frees no boxes, and `File` must be destroyed
                    (use `tracked_arena`, or `leak_ref` for a `forget` type)
  --> main.weir:20:13
   |
20 |     let b = alloc_ref(t, File { fd: 4, name: "close b" });
   |             ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

Unchecked, the run reaches `destroy t`. Neither file is closed, and the monitor reports it:

```text unchecked
violation[explicit-drop]: `File` is released with its region without being destroyed at 14:5
trace: closing
```

An arena frees nothing until it ends. A *pool* frees one value at a time. `pool()` creates one. `p.gen_new(v)` stores `v` and returns a handle `Gen<T> in p`, and `p.free_node(g)` takes the value out again. `g.hits` reads a field of the value in place and `g.hits = v` writes it; `*g` copies the whole value out and `*g = v` replaces it. A handle carries a generation number, so a handle to a freed slot is caught even after the slot holds something new. Every read, write and free checks the generation. A stale handle is a panic, so these operations need `Panic`:

```weir
struct Entry {
    hits: Int,
}

fn bump<p>(g: Gen<Entry> in p) with Panic {
    g.hits += 1;
}

fn main() -> Int with Alloc, Panic {
    let p = pool();
    let old = p.gen_new(Entry { hits: 0 });
    bump(old);
    p.free_node(old);
    event("freed");
    let next = p.gen_new(Entry { hits: 10 });
    bump(next);
    if !gen_live(p, old) { event("old is stale") }
    (*old).hits
}
```

```text
outcome: halt "stale pool handle" at 17:9
trace: freed, old is stale, fatal:stale pool handle
```

`next` may reuse the slot `old` pointed to, and `(*old).hits` still does not read `next`'s entry. `gen_live(p, old)` asks whether a handle is still valid and never panics. No handler catches this panic, so the program halts. Lesson 12 shows how a `Panic` handler answers instead. A field is read and written where it is, so `Entry` need not be `copy`; only `*g`, which copies the whole value out, needs a `copy` value (otherwise ``error[W-Move]: cannot copy non-`copy` `Entry` with `gen_get`; use `gen_set` or `gen_free` ``). Nothing borrows into a node, since `free_node` could end the borrow: `&g.hits` is a `W-Type` error.

Try it: remove `with Panic` from `bump`. A generation check needs a capability to report failure to:

```weir
struct Entry {
    hits: Int,
}

fn bump<p>(g: Gen<Entry> in p) {
    g.hits += 1;
}

fn main() -> Int with Alloc, Panic {
    let p = pool();
    let old = p.gen_new(Entry { hits: 0 });
    bump(old);
    p.free_node(old);
    event("freed");
    let next = p.gen_new(Entry { hits: 10 });
    bump(next);
    if !gen_live(p, old) { event("old is stale") }
    (*old).hits
}
```

```text
error[S-Cap]: no `Panic` capability in scope
 --> main.weir:6:5
  |
6 |     g.hits += 1;
  |     ^
help: add `Panic` to the row of `bump`
  |
5 | fn bump<p>(g: Gen<Entry> in p) with Panic {
  |                                +++++++++++
```

A callback can be region-polymorphic too. `for<r> fn(&Box<Req> in r) -> Box<Reply> in r with Alloc in r` is a function that works in any region the caller picks: it reads a request there and allocates its reply there. `serve` gives each request its own arena, and both the request and the reply are freed when that arena ends:

```weir
struct Req {
    n: Int,
}

struct Reply {
    code: Int,
}

fn serve(handle: for<r> fn(&Box<Req> in r) -> Box<Reply> in r with Alloc in r) -> Int with
    Panic,
    Alloc,
{
    let total = 0;
    for i in 1..3 {
        let frame = arena();
        with frame;
        let req = new Req { n: i };
        let reply = handle(&req);
        event("reply");
        total += reply.code
    }
    total
}

fn main() -> Int with Panic, Alloc {
    serve(|req| new Reply { code: req.n * 100 })
}
```

```text
outcome: value 300
trace: reply, reply
```

The closure `|req| new Reply { … }` takes its type from `serve`'s parameter. Its `new` allocates in whatever region `r` is when it is called.

## 12. Integers, buffers and facts

`u8` … `u64`, `i8` … `i64`, `usize` and `isize` trap on overflow and on division by zero. A trap is the `Panic` effect, so arithmetic that can trap needs `Panic` in its row. Here 200 + 100 overflows a `u8`, and the handler answers 255 instead:

```weir
fn add_bytes(a: u8, b: u8) -> u8 with Panic {
    a + b
}

handler Clamp for Panic {
    fn panic(m: Str) {
        event(m);
        255u8
    }
}

fn main() -> u8 {
    with Clamp { add_bytes(200, 100) }
}
```

```text
outcome: value 255
trace: integer overflow
```

With no handler, the trap halts the program and names where: `outcome: halt "integer overflow" at 2:5`, the `a + b` at line 2, column 5.

`wrapping { … }` never traps: 300 wraps to 44. This `add_bytes` has an empty row, and the checker holds it to that: it cannot panic, allocate or block in its own code; a callback's effects are its writer's. The saturating operators `+|`, `-|` and `*|` and the `checked_*` and `saturating_*` methods never trap either, on `Int` as on the fixed-width types (`200u8 +| 100u8` is `255u8`, `Int::MAX.checked_add(1)` is `None`), nor do the bit methods `count_ones`, `leading_zeros`, `trailing_zeros`, `swap_bytes`, `rotate_left` and `rotate_right`, which read the two's-complement bits and return the receiver's type (`0u8.leading_zeros()` is `8u8`). Each integer type names its bounds and width, `i16::MIN`, `u8::MAX`, `Int::MIN`, `u32::BITS`, and a negative literal is one constant, so `-32768i16` is `i16::MIN`.

```weir
fn add_bytes(a: u8, b: u8) -> u8 {
    wrapping { a + b }
}

fn main() -> u8 {
    add_bytes(200, 100)
}
```

```text
outcome: value 44
trace:
```

A `+` or `-` with no `Panic` in its row must be proved safe. A dominating `if` supplies the proof. `next` adds one only while `n` is below the top of `u8`, and `gap` subtracts only when it cannot go negative:

```weir
fn next(n: u8) -> u8 {
    if n < 255 { n + 1 } else { 255 }
}

fn gap(hi: u8, lo: u8) -> u8 {
    if lo <= hi { hi - lo } else { 0 }
}

fn main() -> u8 {
    gap(next(9), 4)
}
```

```text
outcome: value 6
trace:
```

Neither function has `Panic`. Facts compare a value with a constant or with another value, and bound a sum or difference by its operands' bounds, so `a + b` is proved under `if a < 100 && b < 100`, where it is at most `198`. With no fact about `n`, only its type's range bounds it. Try it: replace the body of `next` with `n + 1`.

```weir
fn next(n: u8) -> u8 {
    n + 1
}

fn main() -> u8 {
    next(9)
}
```

```text
error[R-OverflowFact]: `+` may overflow
 --> main.weir:2:5
  |
2 |     n + 1
  |     ^^^^^
  = no fact keeps `n` below the top of the range of `u8`; no fact here names `n` beyond its type;
    put `Panic` in the row to trap instead, use a wrapping or `checked_` form, or establish it with
    a dominating `if`
help: add `Panic` to the row of `next`
  |
1 | fn next(n: u8) -> u8 with Panic {
  |                      +++++++++++
```

`f32` and `f64` are IEEE 754 floats. No float operation traps (dividing by zero gives an infinity, `0.0 / 0.0` a NaN), so float arithmetic needs no `Panic`, and `wrapping { … }` leaves it as it is. Each operation is correctly rounded, so a program gives the same digits on every machine. `1.5` is an `f64` unless its context wants an `f32`; `1` is never a float. A NaN equals nothing, itself included, and `!=` is the only comparison that holds of it. Methods such as `sqrt`, `abs`, `min` and `mul_add` are built in, and `x.nearest::<f64>()` converts an integer to the nearest float:

```weir
fn hypot(a: f64, b: f64) -> f64 {
    (a * a + b * b).sqrt()
}

fn main() -> f64 {
    let nan = 0.0 / 0.0;
    let x = 0.1 + 0.2;
    if nan != nan && x != 0.3 { hypot(3.0, 4.0) + x } else { 0.0 }
}
```

```text
outcome: value 5.3
trace:
```

Because `==` is not reflexive on a NaN, floats implement none of `Eq`, `Ord` and `Hash`: a `HashMap<f64, V>` or a `sort` of a `Buf<f64>` is an error, not a wrong answer.

`Buf<T>` is a growable buffer. `Buf::with_capacity(n)` allocates, so `main` holds `Alloc`, which also frees the buffer. `v.push(x)` appends, `v.len()` is the length, and `v[i]` reads element `i`. Its index must be proved below `v.len()`. A `requires` clause states that fact on a function's parameters: `at` assumes it, and every call must establish it. `for x in &v` visits each element by reference.

```weir
// Sum a buffer by index; `at` requires its index to be in range.
use std::buf::{Buf};

fn at(v: &Buf<Int>, i: usize) -> Int requires i < v.len() {
    v[i]
}

fn main() -> Int with Alloc {
    let v: Buf<Int> = Buf::with_capacity(4);
    v.push(10);
    v.push(20);
    v.push(30);
    let s = 0;
    for x in &v { s +%= *x };
    if 2 < v.len() { s +% at(&v, 2) } else { 0 }
}
```

```text
outcome: value 90
trace:
```

The `if` at the call site establishes `at`'s `requires`. Try it: replace that `if` line with `s +% at(&v, 2)`.

```weir
use std::buf::{Buf};

fn at(v: &Buf<Int>, i: usize) -> Int requires i < v.len() {
    v[i]
}

fn main() -> Int with Alloc {
    let v: Buf<Int> = Buf::with_capacity(4);
    v.push(10);
    v.push(20);
    v.push(30);
    let s = 0;
    for x in &v { s +%= *x };
    s +% at(&v, 2)
}
```

```text
error[R-EntryFact]: `at(&v, 2)` needs `2usize < v.len`
  --> main.weir:14:10
   |
14 |     s +% at(&v, 2)
   |          ^^^^^^^^^
   = `at` requires `i < v.len` at entry, and no fact here proves it; the facts here about `v.len`:
     v.len >= 0; establish it with a dominating `if`, or call a checked form
```

What the checker knows at a point is a set of facts, each comparing a value (a local, a field, a length such as `v.len`, or one of those plus or minus a literal) with a constant or with another value. A comparison proves exactly what it says, with one step of slack: under `if i < n`, `i + 1` cannot overflow, since `i + 1 <= n`, but `i + 4` can, so a loop that reads four elements at a time tests `n >= 4 && i <= n - 4` itself (`if i + 4 <= n` computes the very sum it means to guard, unproved). Only a comparison the code makes establishes a fact. A `Bool` a function returns says nothing the checker can use: after `if is_digit(c)`, nothing is known about `c`, so test the value itself (`if c >= b'0' && c <= b'9'`). Inside `while c { … }` the condition `c` holds; after the loop only its negation does: after `while i < n` that is `n <= i`, and a loop that exits by a flag (`while i < n && !done`) leaves nothing known of `i`, since `n <= i || done` is no fact. Where the loop must leave with a fact, leave it by `break` at the point where the fact holds. Finally, facts are about places whose values the checker can follow. A call that takes `&mut v` ends the facts about what it may write through `v`: after a call that may push to or clear `v`, `v.len()` is unknown again and an index into `v` needs a new test, while a fact about a field the call never writes survives it.

A tag and two columns of digits arrive in one packet. The pattern borrows two bytes for the tag, two for the first column and the remaining bytes for the second. A short packet fails the pattern. The length test before the loop rules out an extra or missing digit: a lockstep loop needs equal lengths, unlike `zip`. The range test includes both ends; the chain spells out the same test on the other column.

```weir
fn score(packet: &[u8]) -> Option<u8> {
    let [tag @ ..[2], left @ ..[2], right @ ..] = packet else { return None };
    if tag != b"ID" { return None };
    if left.len() != right.len() { return None };
    let total = 0u8;
    for a in left, b in right {
        let x = *a;
        let y = *b;
        if !(x in b'0'..=b'9' && b'0' <= y <= b'9') { return None };
        if x == y { total +%= 1 }
    }
    Some(total)
}

fn main() -> u8 {
    score(b"ID1232") ?? 0
}
```

```text
outcome: value 1
trace:
```

A generic type's kinds and what destroying it needs come from its type arguments, so buffers nest wherever a type is written: in a signature, a `let` or a struct field. Here `Table` owns a `Buf<Buf<u8>>`; destroying `t` at the end of `main` destroys each row, then the outer storage, with the `Free` in scope. `&t.rows[i]` borrows a row, since a `Buf<u8>` is not `copy` and cannot be read out by value.

```weir
// A table owns its rows: a buffer of byte buffers in a field.
use std::buf::{Buf};

struct Table {
    rows: Buf<Buf<u8>>,
}

fn width(t: &Table, i: usize) -> usize requires i < t.rows.len() {
    let row = &t.rows[i];
    row.len()
}

fn main() -> usize with Alloc {
    let row: Buf<u8> = Buf::new();
    row.push(7);
    row.push(8);
    let t = Table { rows: Buf::new() };
    t.rows.push(row);
    if 0 < t.rows.len() { width(&t, 0) } else { 0 }
}
```

```text
outcome: value 2
trace:
```

A `const` names a value the compiler computes once, before it checks the program, by running its initialiser. `[u8; N]` is an array of `N` bytes and `[0u8; N]` makes one zeroed. A `usize` `const` can be that length, and a fact too: `for i in 0..LEN` proves `i < LEN`, which is what `get` requires and what indexes `b` with no `Panic`. A fact may also compute with `const`s, as `requires i < LEN * 2` or `ensures result <= b.len() - LEN` would. The initialiser `4 * 4` may use `Panic`, `Alloc` and `Free`, which the compiler supplies while it runs:

```weir
const LEN: usize = 4 * 4;

// Byte `i` of a buffer of LEN bytes; the caller proves the index in range.
fn get(b: &[u8; LEN], i: usize) -> u8 requires i < LEN {
    b[i]
}

fn main() -> usize {
    let b = [0u8; LEN];
    let s: usize = 0;
    for i in 0..LEN {
        b[i] = 2;
        s +%= usize::from(get(&b, i));
    }
    s
}
```

```text
outcome: value 32
trace:
```

Try it: make the initialiser overflow. Its panic stops the compiler's run, and the error names the `const` and the panic site:

```weir
const LEN: usize = 4 * 4 - 17;

// Byte `i` of a buffer of LEN bytes; the caller proves the index in range.
fn get(b: &[u8; LEN], i: usize) -> u8 requires i < LEN {
    b[i]
}

fn main() -> usize {
    let b = [0u8; LEN];
    let s: usize = 0;
    for i in 0..LEN {
        b[i] = 2;
        s +%= usize::from(get(&b, i));
    }
    s
}
```

```text
error[R-Comptime]: evaluating `LEN` halts: "integer overflow"
 --> main.weir:1:1
  |
1 | const LEN: usize = 4 * 4 - 17;
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
note: the panic site
 --> main.weir:1:20
  |
1 | const LEN: usize = 4 * 4 - 17;
  |                    ^^^^^^^^^^
```

A struct can state an invariant that every value keeps. `Span` keeps `lo <= hi`, so `width` subtracts with no guard. `step` writes `lo` only under a guard that keeps the invariant:

```weir
struct Span: forget copy invariant lo <= hi {
    lo: usize,
    hi: usize,
}

// `lo <= hi` holds of every Span, so the subtraction cannot wrap.
fn width(s: &Span) -> usize {
    s.hi - s.lo
}

// `lo` moves up one step, and only while it stays below `hi`.
fn step(s: &mut Span) {
    if s.lo < s.hi { s.lo += 1 }
}

fn main() -> usize {
    let s = Span { lo: 2, hi: 9 };
    step(&mut s);
    step(&mut s);
    width(&s)
}
```

```text
outcome: value 5
trace:
```

Try it: remove the `if` from `step`. The write now has no proof, and the checker reports it:

```weir
struct Span: forget copy invariant lo <= hi {
    lo: usize,
    hi: usize,
}

// `lo <= hi` holds of every Span, so the subtraction cannot wrap.
fn width(s: &Span) -> usize {
    s.hi - s.lo
}

// `lo` moves up one step, and only while it stays below `hi`.
fn step(s: &mut Span) {
    s.lo += 1
}

fn main() -> usize {
    let s = Span { lo: 2, hi: 9 };
    step(&mut s);
    step(&mut s);
    width(&s)
}
```

```text
error[R-OverflowFact]: `+` may overflow
  --> main.weir:13:5
   |
13 |     s.lo += 1
   |     ^^^^^^^^^
   = no fact keeps `s.lo` below the top of the range of `usize`; no fact here names `s.lo` beyond
     its type; put `Panic` in the row to trap instead, use a wrapping or `checked_` form, or
     establish it with a dominating `if`
help: add `Panic` to the row of `step`
   |
12 | fn step(s: &mut Span) with Panic {
   |                       +++++++++++

error[R-Invariant]: this write may break `Span`'s invariant `lo <= hi`
  --> main.weir:13:5
   |
13 |     s.lo += 1
   |     ^^^^^^^^^
   = the facts here do not entail it
```

`&v[lo..hi]` is a view `&[T]` of elements `lo` to `hi`, as in Rust. Its bounds need a proof like an index: `hi <= v.len()`. Where a `&[T]` is expected, `&v` alone is the whole view, as `&Vec<T>` is in Rust, with no bound to prove (`&mut v` for a `&mut [T]`; a `b: &Buf<T>` passes as it is). `&v[i]` is a reference into the buffer, so the buffer cannot grow while that reference is live.

```weir
use std::buf::{Buf};

fn total(s: &[Int]) -> Int {
    let t = 0;
    for x in s { t +%= *x };
    t
}

fn main() -> Int with Alloc {
    let v: Buf<Int> = Buf::with_capacity(8);
    for i in 0..5 { v.push(i) };
    if 4 <= v.len() {
        let e = &v[0];
        total(&v[1..4]) +% *e
    } else {
        0
    }
}
```

```text
outcome: value 6
trace:
```

Growing the buffer while `e` is live is rejected. `Panic` lets `&v[0]` use the checked form, so the growth is the only error:

```weir
use std::buf::{Buf};

fn main() -> Int with Alloc, Panic {
    let v: Buf<Int> = Buf::with_capacity(8);
    v.push(1);
    let e = &v[0];
    v.push(2);
    *e
}
```

```text
error[R-Escape]: `e` depends on the shape of `v` it was borrowed from (its variant or its elements),
                 which a write may have changed
 --> main.weir:8:6
  |
8 |     *e
  |      ^
```

An array `[T; N]` holds its `N` elements inline, in a local, a field or a frame, with no allocation; `N` is a literal or a `const`. `[x; N]` repeats a `copy` value and `[a, b, c]` lists the elements (`[0; 4]` is `[Int; 4]`; a byte array is `[0u8; N]`). Elements are read, borrowed and written as a buffer's are: `a[i]` copies one, `&a[i]` and `&mut a[i]` borrow one, `a[i] = x` and `a[i].f = x` write in place, and without `Panic` the index must be proved below `N`. `&a` goes wherever a `&[T]` view is expected, `a.iter()` yields a `&T` borrow of each element, `for v in &a` borrows each too, and `a.len()` is `N`. An array is `copy` when its element type is, a byte array `[u8; N]` included: using it by value copies all `N` elements, whatever `N` is, and nothing warns of a large copy, so lend a big one as `&a`.

```weir
struct Voice: copy {
    pos: Int,
    gain: i16,
}

fn loudest(vs: &[Voice]) -> i16 {
    let top = 0i16;
    for v in vs { if v.gain > top { top = v.gain } }
    top
}

fn main() -> Int {
    let voices = [Voice { pos: 0, gain: 0 }; 8];
    voices[3].gain = 9;
    voices[5].pos = 2;
    let moving = 0;
    for v in voices.iter() { if v.pos > 0 { moving +%= 1 } }
    Int::from(loudest(&voices)) +% moving
}
```

```text
outcome: value 10
trace:
```

A borrow of one element lends the whole array, so no other element is written while it lives:

```weir
fn main() -> Int with Panic {
    let a = [1, 2, 3];
    let first = &a[0];
    a[2] = 7;
    *first
}
```

```text
error[R-Loan]: `first` holds the shared loan `&a`, ended by `&mut a`
 --> main.weir:5:6
  |
5 |     *first
  |      ^^^^^
  = while a borrow is live, nothing else borrows its place `&mut` or writes it
note: the loan is taken here
 --> main.weir:3:18
  |
3 |     let first = &a[0];
  |                  ^
note: and ended here
 --> main.weir:4:5
  |
4 |     a[2] = 7;
  |     ^
```

The rule holds the other way too, as in Rust: a shared borrow ends a live `&mut` of what it borrows, so with `let m = &mut a;` before `let first = &a[0];`, the next use of `m` is R-Loan, and so it is after `let x = a[0];`, since indexing borrows the array. Read through `m` instead (`let first = &m[0];`). A local or a field read by value takes no borrow, so `let x = p.b;` beside a live `&mut p` is allowed.

`replace(&mut place, v)` stores `v` in `place` and returns the old value. `let p: Pair;` declares a value that is filled in field by field, and a `&out` parameter must be filled on every path before it returns:

```weir
struct Pair {
    a: Int,
    b: Int,
}

// `p` is written one field at a time; the caller sees both fields afterwards.
fn fill(p: &out Pair, x: Int) {
    p.a = x;
    p.b = x +% 1;
}

fn main() -> Int with Panic {
    let p: Pair;
    p.a = 1;
    p.b = 2;
    let q: Pair;
    fill(&out q, 10);
    let old = replace(&mut p.a, 40);
    old + p.a + q.b
}
```

```text
outcome: value 52
trace:
```

Try it: delete `p.b = x +% 1;` from `fill`:

```weir
struct Pair {
    a: Int,
    b: Int,
}

// `p` is written one field at a time; the caller sees both fields afterwards.
fn fill(p: &out Pair, x: Int) {
    p.a = x;
}

fn main() -> Int with Panic {
    let p: Pair;
    p.a = 1;
    p.b = 2;
    let q: Pair;
    fill(&out q, 10);
    let old = replace(&mut p.a, 40);
    old + p.a + q.b
}
```

```text
error[R-Init]: `&out` parameter `p` of `fill` is not initialised on every path to its return
 --> main.weir:9:1
  |
9 | }
  | ^
```

`Simd<T, N>` is `N` lanes of a fixed-width integer or float type `T`, with `N` a power of two and the whole at most 64 bytes. Each scalar operation works on it lane by lane: `+%` and `&` on integers, `+` and `*` on floats, `+` on integers only with `Panic` in the row, trapping if any lane overflows. A comparison gives a `Mask<T, N>`, one boolean per lane, so it is a method (`a.simd_eq(b)`, `simd_lt`, …) and `==` on vectors is an error. A mask answers `any()`, `all()`, `count()` (the set lanes), `to_bits()` (lane `k` is bit `k`) and `first_set()`, and `m.select(a, b)` picks each lane from `a` or `b`. `Simd::<T, N>::load(s, i)` reads `N` elements of a slice from `i` on; like `v[i]`, it needs the facts to prove `i + N <= s.len()`, or `Panic` in the row. A float `reduce_add` adds lane `k` to lane `k + N/2`, halving until one lane is left, so the sum has the same digits on every machine. Native code gives a 16-byte compare one SSE2 instruction:

```weir
// The first of sixteen bytes equal to `b`, one compare for the whole group.
use std::buf::{Buf};

fn find16(s: &[u8], b: u8) -> Option<usize> {
    if 16 <= s.len() {
        Simd::<u8, 16>::load(s, 0).simd_eq(Simd::splat(b)).first_set()
    } else {
        None
    }
}

fn main() -> Int with Alloc {
    let bytes: Buf<u8> = Buf::with_capacity(16);
    for i in 0..16 { bytes.push(i *% 7 & 15) };
    let at = find16(&bytes, 5).map(|k| k.sat::<Int>()) ?? -1;
    let v = Simd::<f64, 4>::splat(0.5) * Simd::splat(3.0);
    let total = v.reduce_add();
    at *% 100 +% total.sat::<Int>()
}
```

```text
outcome: value 306
trace:
```

Try it: drop the `if` around the load. The load then needs `16 <= s.len`, which nothing in `find16` shows; the checker offers to write it as `find16`'s `requires`, after which its caller must show it, which a borrow made in the argument cannot: bind the view with `let` and test its length there, or keep the test inside:

```weir
// The first of sixteen bytes equal to `b`, one compare for the whole group.
use std::buf::{Buf};

fn find16(s: &[u8], b: u8) -> Option<usize> {
    Simd::<u8, 16>::load(s, 0).simd_eq(Simd::splat(b)).first_set()
}

fn main() -> Int with Alloc {
    let bytes: Buf<u8> = Buf::with_capacity(16);
    for i in 0..16 { bytes.push(i *% 7 & 15) };
    let at = find16(&bytes, 5).map(|k| k.sat::<Int>()) ?? -1;
    let v = Simd::<f64, 4>::splat(0.5) * Simd::splat(3.0);
    let total = v.reduce_add();
    at *% 100 +% total.sat::<Int>()
}
```

```text
error[R-EntryFact]: `Simd::<u8, 16>::load(s, 0)` needs `0usize + 16 <= s.len`
 --> main.weir:5:5
  |
5 |     Simd::<u8, 16>::load(s, 0).simd_eq(Simd::splat(b)).first_set()
  |     ^^^^^^^^^^^^^^^^^^^^^^^^^^
  = `load_le` requires `at + 16 <= b.len` at entry, and no fact here proves it; no fact here names
    `s.len` beyond its type; establish it with a dominating `if`, write `requires 16 <= s.len` on
    `find16` so its callers establish it, or call a checked form
help: write `requires 16 <= s.len` on `find16`
  |
4 | fn find16(s: &[u8], b: u8) -> Option<usize> requires 16 <= s.len {
  |                                             +++++++++++++++++++++
```

A format's fast path rarely needs a `Simd` of its own: `std::scan` has the loops. `blocks(b, from, fill)` visits a byte view 64 bytes at a time, its last block padded with `fill`; a block's tests answer a `u64` whose bit `k` is the block's byte `k`, with the padding never set, so counting is `count_ones` and the bit operators combine tests. `Quotes` carries, from block to block, which bytes lie inside double-quoted strings (a backslash escaping the quote after it), and the searches (`find`, `count`, `skip_while`, …) take a whole view:

```weir
// The lines of a CSV text, and the commas that end a field: those outside quotes.
use std::scan::{Quotes, blocks, count, find};

fn commas(b: &[u8]) -> usize {
    let q = Quotes::new();
    let n: usize = 0;
    for blk in blocks(b, 0, b' ') {
        let s = q.next(blk.eq(b'\\'), blk.eq(b'"'));
        n +%= (blk.eq(b',') & !s.inside).count_ones().wrap::<usize>();
    }
    n
}

fn main() -> usize {
    let csv = b"name,motto\nada,\"first, and best\"\nalan,\"no\"\n";
    count(csv, 0, b'\n') *% 1000 +% commas(csv) *% 100 +% find(csv, 0, b'\n')
}
```

```text
outcome: value 3310
trace:
```

## 13. Real-time code

A limit says what code may do while it runs. The prelude's `realtime` is `limit realtime = ground { halt } edges { A };`: underneath, the code may halt the process but not allocate from the heap, block, do I/O or start threads, and it may abort but not suspend. `within realtime` limits a function: nothing it does, directly or through what it calls, may go outside the limit, and every handler supplied to it must keep its own clauses inside the limit. The limit grants nothing: a function still names each capability it uses, `within realtime with Panic` to index with a trap, `within realtime with Process` to stop the process. The root heap allocates from the heap and may block, so it is excluded, but an allocator over memory the function already has is fine. `std::alloc`'s `FixedBuffer(buf, 0)` is one: an `Alloc` that hands out the bytes of `buf` in order, never frees them before its `with` ends, and stops the process when `buf` runs out. Its clauses only halt.

```weir
use std::alloc::{FixedBuffer};

struct Voice: forget {
    id: Int,
}

fn audio_ok(buf: &mut [u8]) within realtime with Process {
    with pool = FixedBuffer(buf, 0);
    let v = new[pool] Voice { id: 1 };
    forget v
}

fn audio_bad() within realtime with Alloc {
    let v = new Voice { id: 1 };
    forget v
}

fn main() with Alloc, Process {
    let buf = [0u8; 64];
    audio_ok(&mut buf);
    audio_bad()
}
```

```text
error[R-BoundSupply]: `audio_bad` runs within `realtime`, but the `Alloc` capability supplied for
                      `Alloc` has clause row {heap, block, halt}
  --> main.weir:21:5
   |
21 |     audio_bad()
   |     ^^^^^^^^^^^
   = {heap, block} is not within `realtime`
```

`: forget` lets `forget v` skip a value's destruction. `new[pool]` names the capability to allocate through explicitly. `audio_ok` has no `Alloc` in its row, so nothing it does can reach the heap; the 64 bytes come from `main`'s frame.

An allocator serves one region, and a value goes to the allocator serving the region its type names, not to the innermost `Alloc`: inside `with pool = FixedBuffer(&mut buf, 0) { … }`, `let b: Buf<i16> in pool = Buf::with_capacity(64)` takes its storage from `buf`, while an unannotated `Buf::with_capacity(64)` stays on the region the outer heap serves. Several buffers may come from one pool, or from pools nested one inside another; pushing into each, and lending them `&mut` to one call, checks, since distinct allocations do not overlap. A function taking them takes views, `fn mix(out: &mut [i16], voices: &mut [Voice])`, which name no region, so it accepts slices of any of them.

A panic in real-time code needs a handler whose own clauses stay inside the limit. The prelude's `RtFailsafe` is one: its `panic` stores `"fault"` through `Signal` and stops the process through `Process`, with nothing formatted or allocated. Install it in the entry the audio thread calls, and run that entry within `realtime` too, so the `Signal` and `Process` it hands `RtFailsafe` are known to stay inside the limit: `fn entry(out: &mut [i16]) within realtime with Signal, Process { with RtFailsafe { callback(out) } }`, where `callback` is `within realtime with Panic`. Without the limit, those capabilities could be any caller's, and the check reports their rows as `names any`, every effect, with `ground { … }` listing what may happen underneath: every ground atom but `diverge` (code that may run forever). A `raise` handler of your own works as well where the callee needs no `terminal` `Panic` (lesson 6's kinds).

Try it: delete `audio_bad` and its call. The program runs.

A limit is written in three parts, each optional: `names` (which effects may be performed: `names only { Log }`, `names except { Stdout }`), `ground` (what may happen underneath, from `heap`, `block`, `io`, `halt`, `thread`, `diverge` and `foreign`) and `edges` (whether the code may abort or suspend). `limit steady = realtime + names only { Signal, Panic, Process };` narrows `realtime` further. A limit can also be put on a callback's type, `f: fn(Int) -> Int within names only {}`, which no closure that performs an effect on a capability it captures can be passed for (R-Envelope), and on a block, `within realtime { … }`. `examples/bounds.weir` uses all three: a `within realtime` function that allocates through a `FixedBuffer`, a callback typed `within names only {}` and a `within realtime` block.

`edges { A }` is the promise not to pause: an audio callback that waits misses its deadline. The compiler holds a function to what it may do, so real-time code may read a clock with `Instant::now()`, which never pauses, and is refused as soon as something it calls may sleep:

```weir
use std::sim::{SimClock};
use std::time::{Clock, Duration, sleep};

fn settle() with Clock {
    sleep(Duration::from_millis(1))
}

fn mix(out: &mut [i16]) within realtime with Clock {
    for x in out { *x = 0 };
    settle()
}

fn main() -> Int {
    with SimClock(0);
    let out = [1i16; 4];
    mix(&mut out);
    Int::from(out[0])
}
```

```text
error[R-Residual]: `sleep` may pause, but `mix` promises not to
  --> main.weir:10:5
   |
10 |     settle()
   |     ^^^^^^^^
note: `settle`, called here, may pause through `sleep`
  --> main.weir:10:5
   |
10 |     settle()
   |     ^^^^^^^^
note: `mix` runs within `realtime` here
  --> main.weir:8:32
   |
 8 | fn mix(out: &mut [i16]) within realtime with Clock {
   |                                ^^^^^^^^
```

Try it: write `with Clock {sleep: tail}` in both rows. `mix` then accepts only a clock whose `sleep` answers at once, as `SimClock`'s does, and the program gives 0. For code that must not pause but may allocate or do I/O, the prelude has `limit nopause = edges { A };`.

An allocator is a handler like any other, so a program can watch its heap. `Counted` passes every request on to the root heap and logs it; `main` runs under it, and only its own `new` shows in the trace:

```weir
use std::alloc::{FixedBuffer};

struct Voice: forget {
    id: Int,
}

handler Counted for Alloc in up with up: Alloc {
    fn alloc(l: Layout) {
        event("heap alloc");
        up.alloc(l)
    }
    fn free(p: Mem) {
        event("heap free");
        up.free(p)
    }
    fn resize(p: &mut Mem, l: Layout) {
        up.resize(p, l)
    }
}

fn audio(buf: &mut [u8]) -> Int within realtime with Process {
    with pool = FixedBuffer(buf, 0);
    let a = new[pool] Voice { id: 1 };
    let b = new[pool] Voice { id: 2 };
    event("two voices");
    let n = b.id;
    forget a;
    forget b;
    n
}

fn main() -> Int with Alloc, Process {
    with h = Counted;
    let tag = new[h] Voice { id: 10 };
    let buf = [0u8; 16];
    let n = audio(&mut buf);
    destroy tag;
    n
}
```

```text
outcome: value 2
trace: heap alloc, two voices, heap free
```

`alloc(l)` is handed the value's `Layout`, its size and alignment, and returns storage: a `Mem`, one block of the handler's region. `free(m)` gives it back, and `resize(m, l)` may grow or shrink it in place to the new layout (leaving it as it is is always correct). A `Mem` carries its size: a block that does not fit the request halts the run where it would become storage, so a handler that keeps blocks to reuse cannot hand out one too small. A `Mem` is linear, so each block goes back exactly once, and a `Layout` is a request: a clause reads it and forwards or refuses it, but cannot make one or keep one for later. An `Alloc` also frees what it allocated, so a row with `Alloc` needs no `Free`. `examples/fixed_buffer.weir` is a longer version.

Try it: make the buffer `[0u8; 8]`. The second `new` finds no room, and the run ends in `halt "abort"` after `heap alloc`.

Destroying a box runs its destructor and then frees its storage through `Free`. The root heap's `Free` returns memory to the heap and may block: its row `{heap, block}` is outside `realtime`'s ground, so a real-time function cannot destroy a box. A callback that swaps data in therefore moves the displaced value out instead. *Retiring* a value hands it, intact, to a *reclaimer*, which holds it until code outside the callback destroys it. `std::retire::Reclaimer<T>` is one, in the standard library: `Reclaimer::new(4)` makes it outside the hot path, four slots for values of type `T`, allocated there. `rc.retire_or_abort(v)` moves `v` into the next slot. `replace(&mut place, v)` swaps a value in and returns the old one. Retiring allocates nothing, frees nothing and runs no destructor; it halts through `Process` if no slot is free, which `realtime` allows. So the callback stays `realtime`:

```weir
use std::retire::{Reclaimer};

struct Patch {
    id: Int,
} drop {
    event("patch freed")
}

struct Synth {
    patch: Patch,
}

fn callback(s: &mut Synth, rc: &mut Reclaimer<Patch>, next: Patch) within realtime with Process {
    let old = replace(&mut s.patch, next);
    rc.retire_or_abort(old);
    event("swapped");
}

fn main() with Alloc, Process {
    let rc: Reclaimer<Patch> = Reclaimer::new(4);
    let s = Synth { patch: Patch { id: 1 } };
    callback(&mut s, &mut rc, Patch { id: 2 });
    event("callback returned");
    rc.reclaim();
    event("reclaimed");
    event("main ends");
}
```

```text
outcome: value ()
trace: swapped, callback returned, patch freed, reclaimed, main ends, patch freed
```

The trace shows when the retired work runs: not at the retire, but at `rc.reclaim()`, after the callback has returned. The first `patch freed` is the displaced patch. The second is the one the synth now holds, destroyed when `main` ends. `reclaim` destroys what was retired, in the order it was retired, where it is called, with the `Free` in scope there, never the callback's, and keeps the slots for the next period; destroying the reclaimer does the same and then frees its slots. A real-time function cannot call `rc.reclaim()` itself: its row is `Free`, outside `realtime`'s ground. A reclaimer's type names the one type it holds and its region, so what a retired value borrows must outlive the reclaimer (R-Escape), and only a type whose destructor needs no more than `Free` can be reclaimed (`reclaim` asks `T: drops {Free}`).

A reclaimer is finite. Each retire takes one slot until the next `reclaim`.

Try it: change the reclaimer to `Reclaimer::new(0)`. The first retire halts before anything is traced: `outcome: halt "abort"`, and an empty trace.

Halting is `retire_or_abort`'s choice. `rc.retire(v)` makes none: it answers `None` when `v` took a slot and `Some(v)` when every slot was taken, handing the value back, and the callback's own code decides. `if let Some(v) = rc.retire(old) { destroy v }` destroys it on the spot, which the checker charges to the callback: fine for `Patch`, whose destructor only records an event, but a patch owning a `Box` would need `Free` there: ``error[R-DropRow]: destroying `v: Patch` frees its storage, which needs a `Free` capability, and none is in scope``. Giving it up with `forget v` needs a `: forget` type.

Code that retires takes the reclaimer as an `&mut` parameter, as `callback` does. `rc.retire_all(&mut v)` retires every element of a `Buf`.

## 14. Threads without data races

`Pool` from `std::task` runs tasks on worker threads (lesson 15 says more of executors): `main` installs it, `spawn(f)` hands it closure `f` as a task, and `with Scope(open()) { fork(|| …); … }` starts each `fork`'s closure as another task, ending only once every one of them has ended. A function that forks names `Tasks` in its row, and `main` chooses the executor. A task may run on another thread, so it must not capture what is not thread-safe, and must not write what the code beside it can see.

```weir
use std::task::{Pool, Scope, Tasks};

fn count(hits: &mut Int) with Panic, Tasks {
    with Scope(open()) {
        fork(|| {
            *hits += 1;
        });
        *hits += 1;
    }
}

fn main() -> Int with Panic, Alloc, Reactor, Sys, Threads {
    let hits = 0;
    let h = &mut hits;
    with Pool(slots(), 2, atomic(false)) { spawn(|| count(h)) };
    hits
}
```

```text
error[R-Spawn]: this uses `hits`, which a cross-thread task writes until its `with` ends
 --> main.weir:8:10
  |
8 |         *hits += 1;
  |          ^^^^
  = a data race
note: held from here until the `with` that runs it ends
 --> main.weir:5:14
  |
5 |         fork(|| {
  |              ^^^^
6 |             *hits += 1;
7 |         });
  |         ^

error[R-Spawn]: this writes, via `hits`, what a cross-thread child captures
 --> main.weir:8:9
  |
8 |         *hits += 1;
  |         ^^^^^^^^^^
note: held from here until the `with` that runs it ends
 --> main.weir:5:14
  |
5 |         fork(|| {
  |              ^^^^
6 |             *hits += 1;
7 |         });
  |         ^
```

Without the checker, the interpreter's data-race monitor catches the two unordered writes:

```text unchecked
violation[data-race]: read of `hits` on thread 4 races with a write on thread 1 at 6:13
trace:
```

An atomic counter is shared safely:

```weir
use std::task::{Pool, Scope, Tasks};

fn count(hits: &Atomic<Int>) with Tasks {
    with Scope(open()) {
        fork(|| {
            let _ = hits.fetch_add(1, SeqCst);
        });
        let _ = hits.fetch_add(1, SeqCst);
    }
}

fn main() -> Int with Alloc, Reactor, Sys, Threads {
    let hits = atomic(0);
    with Pool(slots(), 2, atomic(false)) { spawn(|| count(&hits)) };
    hits.load(SeqCst)
}
```

```text
outcome: value 2
trace:
```

Weir's interpreter simulates threads. `weir explore main.weir` (the playground's **Explore** button) runs every schedule it can choose: here, which worker runs which task and where they interleave, and all 157 give `2`.

Disjoint slices let tasks share a buffer without a race. `&mut v[a..b]` is a `&mut [T]` over the elements from `a` up to `b`, and two `&mut` views of disjoint ranges may be live at once, so each can go to its own task. This program cuts a buffer of 0 to 15 into four quarters and squares each one on a task. The scope waits for all four, and only then does `main` read the buffer back:

```weir
use std::buf::{Buf};
use std::task::{Pool, Scope, Tasks};

fn square(s: &mut [Int]) {
    for x in s { *x = *x *% *x }
}

fn quarters(v: &mut Buf<Int>) with Tasks requires v.len() >= 16 {
    let q0 = &mut v[0..4];
    let q1 = &mut v[4..8];
    let q2 = &mut v[8..12];
    let q3 = &mut v[12..16];
    with Scope(open()) {
        fork(|| { square(q0) });
        fork(|| { square(q1) });
        fork(|| { square(q2) });
        fork(|| { square(q3) })
    }
}

fn main() -> Int with Alloc, Panic, Reactor, Sys, Threads {
    let v: Buf<Int> = Buf::with_capacity(16);
    for i in 0..16 { v.push(i) };
    with Pool(slots(), 2, atomic(false)) { if 16 <= v.len() { quarters(&mut v) } };
    v.iter().copied().sum()
}
```

```text
outcome: value 1240
trace:
```

Each task captures a view the forking code never names again, and the quarters do not overlap, so no two tasks write the same slot. Move the second quarter to `&mut v[3..8]` and it shares slot 3 with the first. Taking the second view ends the first's exclusive loan, so every later use of `q0` is R-Loan (while a borrow is live, nothing else writes its place), and the tasks still race on slot 3 (R-Spawn, the rule for what a task on another thread may capture). The checker rejects the edited program:

```weir
use std::buf::{Buf};
use std::task::{Pool, Scope, Tasks};

fn square(s: &mut [Int]) {
    for x in s { *x = *x *% *x }
}

fn quarters(v: &mut Buf<Int>) with Tasks requires v.len() >= 16 {
    let q0 = &mut v[0..4];
    let q1 = &mut v[3..8];
    let q2 = &mut v[8..12];
    let q3 = &mut v[12..16];
    with Scope(open()) {
        fork(|| { square(q0) });
        fork(|| { square(q1) });
        fork(|| { square(q2) });
        fork(|| { square(q3) })
    }
}

fn main() -> Int with Alloc, Panic, Reactor, Sys, Threads {
    let v: Buf<Int> = Buf::with_capacity(16);
    for i in 0..16 { v.push(i) };
    with Pool(slots(), 2, atomic(false)) { if 16 <= v.len() { quarters(&mut v) } };
    v.iter().copied().sum()
}
```

```text
error[R-Loan]: `q0` holds the exclusive loan `&mut v[0..4]`, ended by `&mut v[3..8]`
  --> main.weir:14:26
   |
14 |         fork(|| { square(q0) });
   |                          ^^
   = while a borrow is live, nothing else borrows its place `&mut` or writes it
note: the loan is taken here
  --> main.weir:9:14
   |
 9 |     let q0 = &mut v[0..4];
   |              ^^^^^^^^^^^^
note: and ended here
  --> main.weir:10:14
   |
10 |     let q1 = &mut v[3..8];
   |              ^^^^^^^^^^^^

error[R-Loan]: `q1` holds the exclusive loan `&mut v[3..8]`, ended by handing on the closure of
               argument 1, which writes it
  --> main.weir:15:26
   |
15 |         fork(|| { square(q1) });
   |                          ^^
   = while a borrow is live, nothing else borrows its place `&mut` or writes it
note: the loan is taken here
  --> main.weir:10:14
   |
10 |     let q1 = &mut v[3..8];
   |              ^^^^^^^^^^^^
note: and ended here
  --> main.weir:14:9
   |
14 |         fork(|| { square(q0) });
   |         ^^^^^^^^^^^^^^^^^^^^^^^

error[R-Spawn]: this uses `q1`, which a cross-thread task writes until its `with` ends: a data race
  --> main.weir:15:26
   |
15 |         fork(|| { square(q1) });
   |                          ^^
note: held from here until the `with` that runs it ends
  --> main.weir:14:14
   |
14 |         fork(|| { square(q0) });
   |              ^^^^^^^^^^^^^^^^^

error[R-Spawn]: this writes, via `q1`, what a cross-thread child captures
  --> main.weir:15:26
   |
15 |         fork(|| { square(q1) });
   |                          ^^
note: held from here until the `with` that runs it ends
  --> main.weir:14:14
   |
14 |         fork(|| { square(q0) });
   |              ^^^^^^^^^^^^^^^^^

error[R-Spawn]: this uses `q1`, which a cross-thread task writes until its `with` ends: a data race
  --> main.weir:15:14
   |
15 |         fork(|| { square(q1) });
   |              ^^^^^^^^^^^^^^^^^
note: held from here until the `with` that runs it ends
  --> main.weir:14:14
   |
14 |         fork(|| { square(q0) });
   |              ^^^^^^^^^^^^^^^^^
```

Without the checker, the interpreter's data-race monitor catches the same overlap while it runs:

```text unchecked
violation[data-race]: read of `slot 3 of a raw allocation` on thread 2 races with a write on thread 1 at 5:23
trace:
```

`par[th] i in 0..n { … }` runs its block on `n` threads at once, `n` an integer evaluated once before they start (a literal, a `const` or a value such as a handler field; 0 runs none), with `i` bound to each branch's index (of `n`'s type, known to be below `n`), and waits for all of them. Starting threads is an authority: `th` names a `Threads` capability, which only the root supplies, and `par` is written only directly in a handler's clause or `finally`, not in a function or a closure. The handler must be `shared cross`: its clauses may run on several threads, so its state is shared and it makes no plain write. A `Mutex<T>` holds a value that only `m.with_lock(|x| …)` reaches: the closure gets `&mut T` while the lock is held, and that needs a `Lock` capability.

```weir
effect Work {
    fn run() -> Int;
}

handler Sum: shared cross for Work with Panic, th: Threads, Lock {
    fn run() {
        let total = mutex(0);
        par[th] i in 0..2 {
            if i == 0 { event("branch 0") } else { event("branch 1") }
            total.with_lock(|t| { *t += i + 1 });
        }
        total.with_lock(|t| *t)
    }
}

fn main() -> Int with Panic, Threads, Lock {
    with Sum { run() }
}
```

```text
outcome: value 3
trace: branch 0, branch 1
```

`weir run` takes one schedule. `weir explore` lets either branch start first and preempts them inside and between their `with_lock` calls, and a branch that finds the lock held waits for it. Every schedule adds both increments: `paths: 9 (all), inconclusive: 0` and `value 3: 9 paths`.

Each branch may assign what it declares and its own `i`. It may not assign, move or `&mut`-borrow a local declared outside the block, or a field of `self`; it reaches shared state through atomics and mutexes.

Try it: make `total` a plain `0`, write `total += i + 1;` in the branch, and return `total`. That is R-Par, R-Spawn's counterpart for the branches of a `par`: ``error[R-Par]: this writes storage the branches of `par` share: a data race`` (at `main.weir:10:13`). Run unchecked, the monitor reports ``violation[data-race]: read of `total` on thread 2 races with a write on thread 1 at 10:13``.

There is no guard value: the `&mut T` lives only inside the closure, which cannot return it (W-ClosureBorrow: a closure handed to a `fn(…)` parameter returns no borrow). The closure also may not suspend. Its envelope is at most `{A}`: it may abort, which releases the lock, but a task that parks while holding a lock blocks every other user of the lock until it is resumed. Here the task parks inside `with_lock`, and the scheduler that would resume it needs the same mutex first:

```weir
use std::sched::{drop_empty, pop, push, queue};

effect Task {
    once fn park();
}

handler Scheduler(mut q: Queue<Unit, once>, m: &Mutex<Int>) for Task with Panic, Lock {
    fn park() cont k {
        push(self.q, k)
    }
    finally {
        event("scheduler: lock");
        self.m.with_lock(|n| { *n += 10 });
        let k = pop(self.q);
        resume k(());
        drop_empty(self.q)
    }
}

fn main() -> Int with Panic, Lock {
    let m = mutex(0);
    with Scheduler(queue(), &m) {
        m.with_lock(|n| {
            event("task: lock");
            park();
            *n += 1;
        });
    };
    m.with_lock(|n| *n)
}
```

```text
error[R-NoReentry]: an argument of `Lock.with_lock` runs inside that op's clause, which holds its
                    receiver, and may enter that instance
  --> main.weir:23:9
   |
23 |         m.with_lock(|n| {
   |         ^^^^^^^^^^^^^^^^^
...
27 |         });
   |         ^^

error[R-Envelope]: `park` may pause, but the callback of `Lock.with_lock`, which runs under the
                   lock, promises not to
  --> main.weir:23:9
   |
23 |         m.with_lock(|n| {
   |         ^^^^^^^^^^^^^^^^^
...
27 |         });
   |         ^^
note: `park` may pause here
  --> main.weir:25:13
   |
25 |             park();
   |             ^^^^^^
```

R-NoReentry is the same bug seen from the other side: `park` enters `Scheduler`'s clauses, which take the lock again. Without the checker the program never finishes:

```text unchecked
outcome: inconclusive (deadlock)
trace: task: lock, scheduler: lock
```

Try it: move `park();` out of the closure, to the line before `m.with_lock`. The task parks before it takes the lock, and the program runs: `outcome: value 11`, `trace: scheduler: lock, task: lock`.

## 15. Tasks and executors

The scheduler of lesson 9 was a handler for one `once` operation. An *executor* is the same thing grown up. The prelude's `LocalExecutor` handles `Io`, whose one operation is `once fn readable()`: wait until a source is ready. It resumes every task on the thread that suspended it. `std::task::Pool`, std's work-stealing executor, handles `Tasks`, and may resume a task on another of its workers. Code that waits is the same under any executor of its effect, so the executor is chosen where it is installed, not where the code is written.

```weir
fn main() with Alloc {
    with io = LocalExecutor;
    let name = rc("conn 1");
    event("waiting");
    io.readable();
    event(*name)
}
```

```text
outcome: value ()
trace: waiting, conn 1
```

`rc(v)` makes a reference-counted `Rc`. Its count is not atomic, so it must never be touched by two threads. The body holds `name` across `io.readable()`. That is fine here: `LocalExecutor` resumes it on the thread that suspended it.

Run it as a task of `Pool`, and its suspension, here a `yield_now()`, becomes a point where the task may move to another worker. The checker rejects holding a non-portable value across it (R-Migrate, the rule for what a task holds where it may change threads):

```weir
use std::task::{Pool};

fn main() with Alloc, Reactor, Sys, Threads {
    with Pool(slots(), 2, atomic(false));
    spawn(|| {
        let name = rc("conn 1");
        event("waiting");
        yield_now();
        event(*name);
        destroy name
    })
}
```

```text
error[R-Migrate]: `Pool.yield_now` may suspend under the `strict` migrating handler of `Pool`, and
                  the suspension state holds non-portable `name: Rc<Str> in heap`
 --> main.weir:8:9
  |
8 |         yield_now();
  |         ^^^^^^^^^^^
```

Without the checker, the program runs until the bug happens: `weir explore --unchecked main.weir` finds the schedule where the other worker takes the task up, and reports ``violation[migration]: non-portable `<rc>` created on thread 0 is accessed on thread 1 at 9:19``. `Pool` is declared `strict`, and that is what makes every suspension on it a migration point. What moves is the task, the frames between the suspension and the pool's `with`: the code around the `with` stays on its thread.

Try it: replace `rc("conn 1")` with `"conn 1"` and `*name` with `name`. A `Str` is portable, and the program runs under `Pool`.

To share a value between threads, count it atomically: `arc(v)` makes an `Arc`, whose count every thread may change. An `Arc<T>` is portable when `T` is, so `par` branches may share one, and each branch's `arc_clone(&cfg)` is a handle of its own that is dropped at the branch's end. The last handle dropped, on whichever thread, runs the payload's `drop`:

```weir
struct Config {
    name: Str,
} drop {
    event("config freed")
}

effect Work {
    fn run() -> Int;
}

handler Pool: shared cross for Work with th: Threads, Alloc {
    fn run() {
        let cfg = arc(Config { name: "conn" });
        par[th] _i in 0..2 {
            let mine = arc_clone(&cfg);
            event((*mine).name);
        }
        2
    }
}

fn main() -> Int with Threads, Alloc {
    with Pool { run() }
}
```

```text
outcome: value 2
trace: conn, conn, config freed
```

Every handle reads the same payload, so it is read-only: `(*mine).name = "other";` in a branch is ``error[W-Type]: this writes an `Arc`'s payload `Config`, which every handle shares on any thread`` (at `main.weir:16:13`), and the message adds that it is read-only, written only through a `Mutex` or `Atomic` in it. Shared state that changes goes in a `Mutex` or an `Atomic` inside the `Arc`. Try it: write `rc` and `rc_clone` instead. That is R-Par: ``error[R-Par]: the branches of `par` share `cfg: Rc<Config>`, which is not portable`` (at `main.weir:14:9`), and run unchecked, the migration monitor reports the branch reading an `Rc` made on thread 0.

### Channels between tasks

Tasks that hand values to one another use `std::sync::Channel`, a bounded queue that any number of tasks send into and receive from, like Go's buffered channels. `send` waits while the channel is full and `recv` while it is empty. A waiting task is parked in the executor's table, and the other side's `recv` or `send` wakes it, so a waiting task holds no thread and polls nothing. Here one producer sends 1 to 100 through four slots to two consumers, on `std::task::Pool`, std's work-stealing executor, with two worker threads:

```weir
use std::task::{Tasks, Pool};
use std::sync::{Channel};

fn produce(c: &Channel<Int>, n: Int) with Tasks, Lock, Alloc {
    for i in 1..=n {
        let _ = c.send(i);
    };
    c.close()
}

fn consume(c: &Channel<Int>, total: &Atomic<Int>) with Tasks, Lock, Alloc {
    while let Some(v) = c.recv() {
        let _ = total.fetch_add(v, SeqCst);
    }
}

fn main() -> Int with Alloc, Lock, Reactor, Sys, Threads {
    let c: Channel<Int> = Channel::new(4);
    let total = atomic(0);
    with Pool(slots(), 2, atomic(false)) {
        spawn(|| produce(&c, 100));
        spawn(|| consume(&c, &total));
        spawn(|| consume(&c, &total))
    };
    total.load(SeqCst)
}
```

```text
outcome: value 5050
trace:
```

- The tasks borrow `c` and `total`. They were made before the `with`, which ends only once every task has, so they outlive the tasks.
- `close()` is how the producer says it is done. From then on `send` hands its value back as `Err(v)`, and `recv` answers what is still buffered, then `None`, which ends each consumer's loop.
- `with Tasks, Lock, Alloc`: waiting needs the executor (`Tasks`), and the channel's wait queues need the root's `Lock` and `Alloc`. A bare `with Tasks` admits every std executor, and those may move a task to another thread when it waits, so what a task holds across a wait must be portable. `Int` is.

`weir run` takes one schedule. Built natively, which consumer takes which value is up to the scheduler, and the total is always 5050. The waits are made of three operations that every std executor's `Tasks` provides: `waker()` makes a key, `park(w)` suspends the task under it, and `wake(w)` readies it again, at once if the wake came first. `std::sync::Notify` wraps them as a wake-up one task sends another, with tokio's semantics: a notification sent before anyone waits is kept for the next wait. A fourth operation, `yield_now()`, gives up the task's turn without waiting for anything. The task is ready again at once, behind the tasks ready now, and under `weir explore` each yield is a point where another task may run first.

Try it: in `consume`, after the `fetch_add`, add `let r = rc(v); yield_now(); destroy r`. The yield is a point where `Pool` may move the task, so this is the error from above, met inside a function bounded by `Tasks`: ``error[R-Migrate]: `Tasks.yield_now` may suspend under a migrating handler, which `Tasks` admits (`Tasks`'s default is `migrates`), and the suspension state holds non-portable `r: Rc<Int>` `` (at `main.weir:15:9`).

To wait for a new value, as a task that streams each change of a shared counter does, use `std::sync::Watch` rather than a check followed by `Notify::notified()`. `notify_all()` keeps no notification, so a change that lands between the check and the wait is missed, and the task sleeps until the next change. A `Watch<T>` holds the value and a version. `send(v)` stores the next version and wakes every task waiting. `read(&mut seen)` answers the value and records its version in the caller's `seen`. `changed(&mut seen)` waits until the version differs from `seen`, and it queues the task before it compares, so no change is lost: `let seen = 0usize; loop { let v = w.read(&mut seen); …; w.changed(&mut seen) }`. Its wake takes only the tasks waiting when the value changed. A hand-made "wake everyone queued" loop that pops until the queue is empty also pops tasks that were woken and queued again. On a many-threaded executor such as `std::net::Blocking`, that wakes them over and over.

A channel's values may own memory: a `Channel<Buf<u8>>` carries messages, each destroyed exactly once, by the task that receives it or, still queued, with the channel. `try_send(v)` and `try_recv()` never wait: `Err(TrySendError::Full(v))` hands the value back when the channel is full, `Err(TryRecvError::Empty)` says nothing is buffered, and both answer `Closed` once the channel is closed and drained. `len()`, `capacity()`, `is_empty()` and `is_closed()` read it without waiting. To bound how many tasks do something at once, use `std::sync::Semaphore`: `Semaphore::new(4)` holds four permits, `acquire_permit()` takes one, parking while none is free, and answers it as a `Permit`, whose `release()` gives it back to the oldest waiting task, and `with_permit(|| …)` runs a closure holding one and releases it however the closure ends. A closure taken that way cannot wait itself, so a permit held across a `recv` or a `sleep` is a `Permit`: it is `linear`, so `weir check` refuses a path that forgets to release it, and an abort past it (a panic, a wait the executor cancels) or `?`'s error exit releases it for you.

### A task's result

A task's closure returns `Unit`. To get a value back, the spawner declares a `std::task::Join<T>` before the `with`, the task ends by setting it, and `join()` waits for the value and takes it, as Rust's `JoinHandle::join` does. Here eight tasks each sum the squares of a slice, and the body collects their results in order with `join_all`, which joins each `Join` of a slice in turn into a new `Buf`, and answers their sum, which is the `with`'s value:

```weir
use std::task::{Pool, Join, join_all};
use std::buf::{Buf};

fn squares(lo: Int, hi: Int) -> Int with Panic {
    let t = 0;
    for i in lo..hi { t += i * i };
    t
}

fn main() -> Int with Alloc, Lock, Reactor, Sys, Threads, Panic {
    let parts: Buf<Join<Int>> = Buf::new();
    for _ in 0..8 { parts.push(Join::new()) };
    with Pool(slots(), 4, atomic(false)) {
        for k in 0..8 {
            let part = &parts[k.wrap::<usize>()];
            spawn(|| part.set(squares(k * 100, k * 100 + 100)))
        };
        join_all(&parts[..]).iter().copied().sum()
    }
}
```

```text
outcome: value 170346800
trace:
```

- A `Join` is a cell in the frame that declares it: nothing is allocated for it. The eight here live in a `Buf`, which is why the row has `Alloc`; two would be two locals. A task borrows its cell like anything else it captures, so the cell is declared before the `with`.
- `join()` waits as `recv` does: if the value is not there yet, the task parks under a key that `set` wakes, holding no thread. It needs `Tasks` and the root's `Lock`, which guards the cell.
- `join()` answers an `Int`, not a `Result`. A spawned task is cancelled only by `stop()` (and, once every task waits, the executor's sweep of one parked under a key no task wakes), which cancels every task of the executor at its next wait, the joiner's included, so no `join` sees a task that never finished; a scope's tasks can also be cancelled by their scope (below), and are joined through `race`, which waits for the first value only. A task that can fail sets a `Result<T, E>`.
- A `Join` set and never joined destroys its value where the `Join` goes out of scope, after the `with`. The value must be `owned` and `portable`, since it crosses from the task's thread to the joiner's. It may own memory, a `String` or a `Buf<u8>`, whose destructor frees (`drops {Free}`): `set` replaces a value set and not joined, and destroys it, so its row has `Free`, which `main`'s `Alloc` supplies. It is not `linear`: no cell of std can hold a value that must be consumed explicitly.
- `join_any(&parts[..])` waits for whichever `Join` is set first and answers `Some((i, v))`: the first result of a race. The other tasks run on, and their values wait in their `Join`s for a later `join_any`, a `join`, or their destructor. Inside a scope (below), `race(&js[..])` takes the first and cancels the rest, and `race_within(d, &js[..])` answers `None` once `d` has passed first.

`par` (lesson 14's tool inside a handler) runs a fixed number of branches on threads and joins them; tasks with a `Join` are how a program's own code fans work out and collects the results, under any executor.

### Fork-join: a scope

A `Join` is how a task hands a value back. When the tasks write their results in place, a *scope* is shorter: `with Scope(open()) { fork(|| …); … }` starts each `fork`'s closure as a task of the executor in scope, and the `with` ends only once every one of them has ended. So a task may borrow, even mutably, anything bound outside the `with`, as threads of Rust's `std::thread::scope` may. Here two tasks of a `Pool` square the two halves of one buffer, one forked by a helper into its caller's scope:

```weir
use std::buf::{Buf};
use std::task::{Fork, Pool, Scope};

fn square(s: &mut [Int]) {
    for x in s { *x = *x *% *x }
}

fn square_in(q: &mut [Int]) with Fork inside(q) {
    fork(|| square(q))
}

fn main() -> Int with Alloc, Panic, Reactor, Sys, Threads {
    let v = Buf::with_capacity(8);
    for i in 0..8 { v.push(i) }
    with Pool(slots(), 2, atomic(false)) {
        if let [lo @ ..[4], hi @ ..[4], ..] = &mut v[..] {
            with Scope(open()) {
                fork(|| square(lo));
                square_in(hi)
            };
            event("joined")
        }
    };
    v.iter().copied().sum()
}
```

```text
outcome: value 140
trace: joined
```

- `open()` is an operation of `Tasks`: it makes a group of the executor's tasks, which `Scope` holds and waits for in its `finally`. The program never holds the group itself.
- The pattern borrows two disjoint views of `v`, four elements each, so each task writes its own; two tasks writing one view, or the body writing `lo` before the `with` ends, are errors (R-Spawn), and a task may read nothing bound inside the body, which ends before the tasks do (R-Escape).
- `square_in` forks into whichever scope its caller is in: `Fork` in its row, and `inside(q)` says its task may borrow `q`'s referent, which its caller's scope outlives. A private function's bound is inferred, so it may leave `inside(q)` out; a `pub` one must write it (`Fork inside(q)`). `Fork`'s default is `migrates cross`, so a `pub` row admits a `Pool`'s scope, whose tasks may start on another thread (R-Bound).
- Every exit of the `with` waits, an abort's too: a `throw` crossing it waits for the tasks, then goes on, and what it carries must be portable, since the wait may move the task to another thread. The exit cancels nothing. `cancel_scope()`, from the body or one of the tasks, cancels the scope's tasks, each at its next suspension, and the tasks of every scope they wait at the exit of; the `with` still waits for them. `stop()` cancels every task of the executor, and the executor's sweep of a task parked under a key no task wakes cancels a task of a scope whose wait is parked first. A task cancelled while parked under a key is readied as by a wake and cancelled where it next suspends, so a wait written on `park` looks again at what it waits for, as `std::sync`'s waits do.
- A task may log through a capability it captures, `with Tasks, Log portable` in a `pub` function's row: a `tail` op suspends nothing. A task waits only through the executor's own operations (`Tasks`, and `std::sync`, built on them): one that waits through another capability's `once` op is refused wherever that capability is installed (R-Escape, R-Bound), and a task catches its own `throw` (`fork(|| { let r = with Catch { work() }; … })`), since no abort leaves a task.

`weir explore` runs every interleaving of the two workers, and each ends in 140. A scope's tasks are the executor's, so a fork-join nested in another, or written in a library, starts no thread.

A task waits on its own executor and on no other. `Pool` serves `Tasks` alone, so a task that reads a file cannot use the `Fs` of the function that starts it: ``error[R-Held]: this task may suspend on `Fs`, which is not its executor``. Its closure begins `with Blocking;`, `std::fs`'s handler, and then each read holds the task's thread as a system call does. Under `std::net::Evented` (lesson 20) `Net` serves files and tasks alike. docs/idioms.md §35 and §36 have whole programs of both kinds of work, many files and several child processes; for files alone the loops of `std::parallel` do without tasks.

### Writing an executor

The prelude executors are ordinary handlers, and you can write your own. A real one keeps its tasks in a `Slots` table, a continuation table in the handler's state, which `slots()` makes and `std::sched`'s `slot_…` built-ins work. Waiting tasks submit their I/O to the root `Reactor`, the one capability that drives the device, through `std::device`'s operations:

```weir
use std::device::{op_timeout};
use std::sched::{slot_done, slot_drop, slot_inflight, slot_new, slot_next, slot_push_ready, slot_reap, slot_submit, slot_take, task};

effect Exec {
    once fn readable(src: Int);
    fn spawn(f: held fn());
}

handler Loop(s: Slots<Unit, once>): shared cross for Exec with Reactor {
    once fn readable(src: Int) cont k {
        let w = slot_new(self.s);
        slot_submit(self.s, w, k, op_timeout(src))
    }
    fn spawn(f: fn()) {
        slot_push_ready(self.s, task(f))
    }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                slot_reap(self.s);
            } else {
                break
            }
        }
        slot_drop(self.s)
    }
}

fn main() with Alloc, Reactor {
    with Loop(slots());
    spawn(|| {
        event("a: wait on 1");
        readable(1);
        event("a: 1 is ready")
    });
    spawn(|| {
        event("b: wait on 2");
        readable(2);
        event("b: 2 is ready")
    })
}
```

```text
outcome: value ()
trace: a: wait on 1, b: wait on 2, a: 1 is ready, b: 2 is ready
```

Step by step:

- `spawn` does not run `f`. `task(f)` turns it into a continuation that has not started yet, and `slot_push_ready` puts that on the table's ready list. `held` on the parameter lets the clause keep `f` past the `spawn` call, which is only possible through `task(f)`.
- `readable` takes a `Waker` key with `slot_new`, submits the device op `op_timeout(src)` under that key with `slot_submit`, and parks the task's continuation there. The device completes the op later; the continuation stays in the table.
- `finally` is the event loop. It runs ready tasks with `slot_next`/`slot_take`/`resume`/`slot_done`. When none is ready, it reaps one completed device op with `slot_reap`, which readies the task parked on its key. When nothing is ready and nothing is in flight (`slot_inflight`), it stops. `slot_drop` consumes the table, and only an empty one.

Both tasks submit before either completes. Which in-flight op the device completes first is a choice. `weir run` completes the timer with the earliest deadline first, source 1's (it waits 1 ns, source 2's 2 ns), as a real device does, and the one submitted first among equal deadlines; `weir explore` also runs the other order, and both end `value ()`.

A task's frame is allocated, because the number of tasks is not known until the program runs. Weir requires those frames to come from a named `Alloc` (rule R-FrameAlloc). `slots()` is `slots[c]()` with `c` the `Alloc` in scope, and `task(f)` allocates from the table's `c`. That is why `main` lists `Alloc`.

Try it: remove `Alloc` from `main`'s row. The table has nothing to allocate frames from: ``error[S-Cap]: no `Alloc` capability in scope`` (at `main.weir:31:15`).

`Loop` is `cross`: the tasks of a `held` argument may run on another thread, so the checker checks each spawned closure as it checks a forked task in lesson 14. It is also `shared`, because the tasks capture the `Exec` capability, and only a `shared` handler's capability may be shared that way. Delete `shared` and each `spawn` is R-Spawn: the child ``captures `Loop`, a non-portable `Exec` token``. `examples/kvd.weir` runs this executor's loop on two workers with `par`.

### Shielding a suspension

Lesson 9's `cancel k` unwinds a suspended task, and every `once` operation may be cancelled. So a `once` suspension is an abort edge, and lesson 8's rule applies: a linear value live there is consumed on the abort path, by its canonical consumer or a guard. Sometimes the right answer is the opposite: this wait must not be cancelled. `shield { … }` says that. Inside the block, a suspension on a capability bound outside it has no abort edge. If a handler cancels it anyway, the program halts instead of unwinding.

```weir
#[on_abort = rollback]
struct Tx: linear {}

fn begin() -> Tx {
    event("begin");
    Tx {}
}

fn commit(tx: Tx) {
    event("commit");
    discard tx
}

fn rollback(tx: Tx) {
    event("rollback");
    discard tx
}

handler Impatient for Io {
    once fn readable() cont k {
        event("cancelling");
        cancel k
    }
}

fn main() {
    with io = LocalExecutor {
        let tx = begin();
        shield { io.readable() };
        commit(tx)
    };
    with io = Impatient {
        let tx = begin();
        shield { io.readable() };
        commit(tx)
    }
}
```

```text
outcome: halt "cancel of a suspension inside `shield`"
trace: begin, commit, begin, cancelling
```

Under `LocalExecutor` the wait resumes and `tx` is committed. `Impatient` cancels every wait. Inside `shield`, that halts the program. It does not unwind past the open transaction, so there is no rollback and no commit.

Try it: in the second block, replace `shield { io.readable() };` with `io.readable();`. The wait may now be cancelled while `tx` is open, and it is: the cancellation unwinds the block, `Tx`'s canonical consumer rolls `tx` back (`trace: begin, commit, begin, cancelling, rollback`), and the program ends normally. Then delete the `#[on_abort = rollback]` line as well: with no consumer to run, the open transaction is ``error[R-Edge]: `io.readable` may abort, and linear value `tx: Tx` is live and unguarded`` (at `main.weir:33:9`). Keep the `shield` to make cancellation impossible. A shield covers only capabilities bound outside it, and only until its block ends.

Cleanup may wait the same way. A destructor or an `on_abort` block may suspend, but it must not abort, so a `once` wait in it goes inside `shield`: `struct Conn {} drop with Io { shield { Io.readable() }; event("closed") }` waits on the executor's own `Io` while a cancelled task unwinds, and the task's other waits on that `Io` stay cancellable. Without the `shield`, the destructor's bound needs `readable: linear`, which `LocalExecutor` does not supply (R-Bound: a capability handed to code must meet what that code needs of it, lesson 17).

## 16. Traits, generics and closures

A `trait` is an effect whose operations take a receiver, and an `impl` is its handler. A generic function bounded by a trait receives the capability; with no handler in scope, the program's one `impl` for that type is installed for you. A `fn(…)` parameter takes a closure, which borrows what it captures.

```weir
trait Describe {
    fn describe(&self) -> Str;
}

struct Cat: copy {}

struct Dog: copy {}

impl Describe for Cat {
    fn describe(&self) -> Str {
        "meow"
    }
}

impl Describe for Dog {
    fn describe(&self) -> Str {
        "woof"
    }
}

fn speak<T: Describe>(x: &T) {
    event(x.describe())
}

fn twice(f: fn()) {
    f();
    f()
}

fn main() {
    speak(&Cat {});
    speak(&Dog {});
    let word = "again";
    twice(|| event(word));
}
```

```text
outcome: value ()
trace: meow, woof, again, again
```

Since an `impl` is a handler, a caller can install a different one around `speak` to change what it says.

A closure may return a borrow of what it captures. `pick` returns a borrow of a field of `p`, which it captures. The checker tracks that borrow at each call by name, so `x` and `y` may be read while `p` lives.

```weir
struct Pair {
    a: Int,
    b: Int,
}

fn main() -> Int with Panic {
    let p = Pair { a: 1, b: 2 };
    let pick = |first: Bool| -> &Int { if first { &p.a } else { &p.b } };
    let x = pick(true);
    let y = pick(false);
    *x * 10 + *y
}
```

```text
outcome: value 12
trace:
```

A closure that returns a borrow is called by name only: handed to a `fn(…)` parameter, such as `twice(f: fn(Bool) -> &Int)`, it is W-ClosureBorrow.

Try it: grow the buffer a closure borrows from. `Buf`, the growable buffer of lesson 12, may move its elements on `push`, so `x` must not be read after `v.push(3)`:

```weir
use std::buf::{Buf};

fn main() -> Int with Alloc, Panic {
    let v: Buf<Int> = Buf::new();
    v.push(1);
    v.push(2);
    let pick = |first: Bool| -> &Int { if first { &v[0] } else { &v[1] } };
    let x = pick(true);
    v.push(3);
    *x
}
```

```text
error[R-Escape]: `x` depends on the shape of `v` it was borrowed from (its variant or its elements),
                 which a write may have changed
  --> main.weir:10:6
   |
10 |     *x
   |      ^
```

### A generic sort

A bound like `T: Less` lets one `sort` serve every element type, including types that own memory, such as `Buf<u8>`. `v[j].less(&v[j - 1])` borrows both elements, and `less` keeps neither, so the loop compares them in place. `replace(&mut v[i], x)` stores `x` and hands back the element it displaces. `swap` takes the last element out with `pop`, rotates it through the two slots and pushes it back. That push is why the row has `Alloc`, and why `T` declares `drops {Alloc}`: if the push fails, it destroys the element.

```weir
use std::buf::{Buf};

trait Less {
    fn less(&self, other: &Self) -> Bool;
}

impl Less for Buf<u8> {
    fn less(&self, other: &Buf<u8>) -> Bool {
        for k in 0..self.len() {
            if other.len() <= k { return false }
            if self[k] != other[k] { return self[k] < other[k] }
        };
        self.len() < other.len()
    }
}

fn swap<T: drops {Alloc}>(v: &mut Buf<T>, i: usize, j: usize) with Alloc, Panic {
    let Some(last) = v.pop() else { return };
    let z = if i < v.len() {
        if j < v.len() {
            let x = replace(&mut v[i], last);
            let y = replace(&mut v[j], x);
            replace(&mut v[i], y)
        } else {
            replace(&mut v[i], last)
        }
    } else if j < v.len() {
        replace(&mut v[j], last)
    } else {
        last
    };
    v.push(z);
}

fn sort<T: Less + drops {Alloc}>(v: &mut Buf<T>) with Alloc, Panic {
    for i in 1..v.len() {
        let j = i;
        for _ in 0..i {
            if 0 < j && v[j].less(&v[j - 1]) {
                swap(v, j - 1, j);
                j -= 1;
            }
        }
    }
}

fn word(a: u8, b: u8) -> Buf<u8> with Alloc {
    let w = Buf::new();
    w.push(a);
    w.push(b);
    w
}

fn main() -> u8 with Alloc, Panic {
    let words: Buf<Buf<u8>> = Buf::new();
    words.push(word(3, 1));
    words.push(word(1, 2));
    words.push(word(1, 1));
    sort(&mut words);
    let first = &words[0];
    let last = &words[2];
    first[1] * 10 + last[0]
}
```

```text
outcome: value 13
trace:
```

The element reads are checked, so `Panic` is in the row. A trait call handed `&T` forgets what the checker knew about `v.len`, because a `T` may hold a handle to that very buffer. A `realtime` sort can instead use an `unsafe` `swap` that moves elements with `ptr_read` and `ptr_write` and allocates nothing, and supply its comparison through an installed handler rather than the canonical `impl`. This sort shows how a generic algorithm is checked; the one to call is `v.sort()`, `std::slice`'s `sort` (lesson 21): a stable merge sort with O(n log n) comparisons that re-tests each index instead of panicking and allocates nothing.

A value of a type parameter counts as holding a borrow, since `T` may be `&Int`. So a generic container that stores a `T` it is handed and is then handed it again, as a queue's `send` that retries `self.try_send(v)` until the item fits, is rejected (R-Loan): the stored `v` may borrow what the next call writes. The bound `T: owned` rules borrows out: no value of `T` holds one, anywhere inside it, so `impl<T: copy + owned> Bounded<T>` accepts the retry loop, and calling its `send` on a `Bounded<&Int>` is an error at the call (R-TypeBound, the rule that a type argument meets its parameter's bounds). It plays the part of Rust's `T: 'static`; Weir has places, not lifetimes, so the bound says what the type may not hold rather than how long it lives. An error the missing bound causes says so after what it refused, whichever rule reports it, and suggests `T: owned` at `T`'s declaration.

A container of your own meets the `drops` bound as soon as it holds a type that owns memory. `Stack<T>` wraps a `Buf<T>`. Its `push` may have to destroy `x` (when growing the buffer fails), and destroying a `String` (lesson 22's owned text) frees its bytes, which takes a capability. `drops {Alloc}` says where that capability comes from: the `Alloc` in the method's own row, which also frees. A bound on an `impl` reaches each method only for the capabilities its row names: `new` and `push` have `Alloc`, so their `T` is bounded, while `pop` destroys nothing and has no `Alloc`, so its `T` takes no bound, as if it sat in an `impl<T>` block of its own:

```weir
use std::buf::{Buf};
use std::string::{String};

struct Stack<T> {
    items: Buf<T>,
}

impl<T: drops {Alloc}> Stack<T> {
    fn new() -> Stack<T> with Alloc {
        Stack { items: Buf::new() }
    }

    fn push(&mut self, x: T) with Alloc {
        self.items.push(x)
    }

    fn pop(&mut self) -> Option<T> {
        self.items.pop()
    }
}

fn main() -> usize with Alloc {
    let s: Stack<String> = Stack::new();
    s.push(String::from_str("first"));
    s.push(String::from_str("second"));
    s.push(String::from_str("third"));
    s.pop().map(|top| top.byte_len()) ?? 0
}
```

```text
outcome: value 5
trace:
```

Try it: write the block as `impl<T> Stack<T>`. A `Stack<Int>` still checks, since an `Int` needs nothing to destroy; for `Stack<String>` each `push` in `main` is ``error[R-TypeBound]: destroying `String in heap` runs the drop glue of `Buf`, which needs `Free in heap`, which `T`'s `drops` bound on `Stack::push` does not supply``, and the message goes on to name the edit: `Alloc` in `push`'s row and `T: drops {Alloc}` on it or on its `impl`. A method that destroys a `T` and has no `Alloc` in its row, `fn drop_top(&mut self) { let _ = self.items.pop(); }` in this block, gets the same error at each call with a `String`: give it `with Alloc`.

### Boxed closures

A `fn(…)` parameter is second-class: the closure borrows what it captures and lives only for the call it is passed to. To keep a closure, whether you return it, store it in a field or put it in a buffer, take it by value at a type parameter `F: Fn(A) -> R` (lesson 23), which gives each closure a struct of its own, or box it, which gives every closure of one signature the same type. `Box<dyn Fn(A) -> R>` is a closure in a box, as in Rust. A closure literal written where that type is expected is boxed by the `Alloc` in scope, and destroying the box needs `Free`. A `Box<dyn FnMut(…)>` may also write what it captured, so it is called through the box itself or through `&mut`.

A boxed closure captures by value, and only what cannot dangle: copyable values that hold no borrow, and other boxed closures, which move in. `counter` returns a closure that owns its count, so each counter counts on its own:

```weir
fn counter(start: Int) -> Box<dyn FnMut() -> Int> with Alloc {
    let n = start;
    || {
        n +%= 1;
        n
    }
}

fn main() -> Int with Alloc {
    let a = counter(10);
    let b = counter(100);
    a();
    a();
    b();
    a() +% b()
}
```

```text
outcome: value 115
trace:
```

`a` counted 11, 12 and 13, and `b` counted 101 and 102.

Every closure of one signature has the same box type, whatever it captures, so different closures can share a `Buf`. Here is an event emitter whose handlers are registered with `on` and called in order by `emit`:

```weir
use std::buf::{Buf};

struct Emitter {
    handlers: Buf<Box<dyn Fn(Int)>>,
}

impl Emitter {
    fn on(&mut self, h: Box<dyn Fn(Int)>) with Alloc {
        self.handlers.push(h)
    }

    fn emit(&self, x: Int) {
        for h in &self.handlers {
            h(x);
        }
    }
}

fn main() with Alloc {
    let e = Emitter { handlers: Buf::new() };
    let limit = 10;
    e.on(|_| event("log"));
    e.on(|x| if x > limit { event("over") });
    e.emit(3);
    e.emit(12);
}
```

```text
outcome: value ()
trace: log, log, over
```

A boxed closure holds no capability. The effects it performs are written in its type's row, as in `Box<dyn Fn(Int) -> Int with Log>`, and every call supplies them from the caller's scope. So one box logs through whichever handler is installed where it is called:

```weir
effect Log {
    fn log(msg: Str);
}

handler Loud for Log {
    fn log(_: Str) {
        event("LOUD")
    }
}

handler Quiet for Log {
    fn log(_: Str) {
        event("quiet")
    }
}

fn twice(f: &Box<dyn Fn(Int) -> Int with Log>, x: Int) -> Int with Log {
    f(f(x))
}

fn main() -> Int with Alloc {
    let step = 5;
    let f: Box<dyn Fn(Int) -> Int with Log> = |x| {
        log("step");
        x +% step
    };
    let a = with Loud { twice(&f, 0) };
    let b = with Quiet { twice(&f, a) };
    b
}
```

```text
outcome: value 20
trace: LOUD, LOUD, quiet, quiet
```

That is what lets a box go anywhere. It holds no borrow and no capability, so it can be returned past the handler that was in scope where it was made, held across a suspension that may move its task to another worker, or sent to another thread, and a call can never reach a handler whose `with` has ended. The cost is one dispatch per call: the call switches on which closure the box holds, so code over boxes is compiled once, not once per closure as it is for a `fn(…)` parameter.

Try it: let the closure use the `Log` of the function that makes it:

```weir
effect Log {
    fn log(msg: Str);
}

handler Quiet for Log {
    fn log(_: Str) {
        event("quiet")
    }
}

fn make(step: Int) -> Box<dyn Fn(Int) -> Int> with Alloc, Log {
    |x| {
        log("step");
        x +% step
    }
}

fn main() -> Int with Alloc {
    let f = with Quiet { make(5) };
    f(0)
}
```

```text
error[R-Dyn]: the boxed closure uses capability `Log` of the code it is written in
  --> main.weir:12:5
   |
12 |     |x| {
   |     ^^^^^
...
15 |     }
   |     ^
   = a `dyn` closure holds no capability: name `Log` in its type's row, and each call supplies one
```

`f(0)` runs after `Quiet`'s `with` has ended, so there is no `Log` left for the closure to use. Writing `with Log` in the box's type moves the choice to each call.

### Derived impls

An `impl` can be written once for every type built from parts that have one. `impl DeriveEq<T: reflect(Eq)> Eq for T { … }` is a *named* impl: a handler of `Eq` for any `T` each of whose fields has an `Eq`, and the impl of no type until one names it. `impl Eq for Tree = DeriveEq;` makes it `Tree`'s: the one installed when no handler is in scope.

Inside, `comptime for v in variants::<T>()` repeats its body once per variant of `T`, and `comptime for f in v.fields()` once per field of `v`. The pattern `[v](a)` matches the variant `v` and binds `a` to a borrow of it, and `a.[f]` is its field `f`; it is written in an `if let` or a `let … else`, or as the first of a `match`'s two arms, the second `_`. The body is checked once, for every `T` at once: `a.[f].eq(&b.[f])` uses the `Eq` of the field's type, which `reflect(Eq)` promises and `= DeriveEq` checks for each type it names. `Tree`'s fields are `Int` and `Box<Tree>`, whose `Eq` is the generic one for `Box<T>`, which compares through `Tree`'s own.

```weir
trait Eq {
    fn eq(&self, o: &Self) -> Bool;
}

impl Eq for Int {
    fn eq(&self, o: &Int) -> Bool {
        *self == *o
    }
}

impl<T: Eq> Eq for Box<T> {
    fn eq(&self, o: &Box<T>) -> Bool {
        (**self).eq(&**o)
    }
}

impl DeriveEq<T: reflect(Eq)> Eq for T {
    fn eq(&self, o: &T) -> Bool {
        comptime for v in variants::<T>() {
            if let [v](a) = self {
                let [v](b) = o else { return false };
                comptime for f in v.fields() { if !a.[f].eq(&b.[f]) { return false } }
                return true
            }
        }
        false
    }
}

enum Tree {
    Leaf(Int),
    Node(Box<Tree>, Box<Tree>),
}

impl Eq for Tree = DeriveEq;

fn same(x: &Tree, y: &Tree) {
    if x.eq(y) { event("same") } else { event("different") }
}

fn main() -> Bool with Alloc {
    let t = new Node(new Leaf(1), new Leaf(2));
    let u = new Node(new Leaf(1), new Leaf(2));
    let w = new Node(new Leaf(1), new Node(new Leaf(2), new Leaf(3)));
    same(&*t, &*u);
    same(&*t, &*w);
    t.eq(&u)
}
```

```text
outcome: value true
trace: same, different
```

A loop binder also has a name: `v.name` and `f.name` are the variant's and the field's, and `type_name::<T>()` the type's, each as the program wrote it, whichever module declares the type. A struct is one variant, named after it; a tuple variant's fields are named `0`, `1`, ….

```weir
trait Show {
    fn show(&self);
}

impl Show for Bool {
    fn show(&self) {
        if *self { event("true") } else { event("false") }
    }
}

impl DeriveShow<T: reflect(Show)> Show for T {
    fn show(&self) {
        event(type_name::<T>());
        comptime for v in variants::<T>() {
            if let [v](p) = self {
                event(v.name);
                comptime for f in v.fields() {
                    event(f.name);
                    p.[f].show()
                }
            }
        }
    }
}

struct Mode: copy {
    read: Bool,
    write: Bool,
}

enum Door: copy {
    Shut,
    Open(Bool),
}

impl Show for Mode = DeriveShow;

impl Show for Door = DeriveShow;

fn main() {
    let m = Mode { read: true, write: false };
    let d = Open(true);
    m.show();
    d.show()
}
```

```text
outcome: value ()
trace: Mode, Mode, read, true, write, false, Door, Open, 0, true
```

Try it: give `Mode` a field `size: Int`. `Int` has no `Show`, so `DeriveShow` cannot serve `Mode`, and the error is where `Mode` names it:

```weir
trait Show {
    fn show(&self);
}

impl Show for Bool {
    fn show(&self) {
        if *self { event("true") } else { event("false") }
    }
}

impl DeriveShow<T: reflect(Show)> Show for T {
    fn show(&self) {
        event(type_name::<T>());
        comptime for v in variants::<T>() {
            if let [v](p) = self {
                event(v.name);
                comptime for f in v.fields() {
                    event(f.name);
                    p.[f].show()
                }
            }
        }
    }
}

struct Mode: copy {
    read: Bool,
    size: Int,
}

impl Show for Mode = DeriveShow;

fn main() {
    let m = Mode { read: true, size: 4 };
    m.show()
}
```

```text
error[R-Reflect]: `Mode` does not satisfy `T: reflect(Show)` of handler `DeriveShow`
  --> main.weir:31:22
   |
31 | impl Show for Mode = DeriveShow;
   |                      ^^^^^^^^^^
   = field `size: Int` of `Mode` has no canonical `Show`
```

### Comparison operators

The standard library's `std::cmp` holds the `Eq` and `DeriveEq` written out above, an `Ord` whose `cmp` gives an `Order` (`Less`, `Equal` or `Greater`), and its derive `DeriveOrd`. The comparison operators call them: on anything but a number or a `Bool`, `a == b` is `a.eq(&b)`, `a != b` its negation, and `a < b` asks `a.cmp(&b)` for `Less`. So a type compares once it has an impl: `Str`, `String`, `&[u8]`, `Option`, `Result`, `Box` and `Buf` have theirs, and a struct or enum takes one by naming a derive; without one, `==` is an error that names the line to add. A `match` on an `Order` writes its variants bare, as the scrutinee's type says which enum they are.

```weir
use std::cmp::{Eq, Ord, Order, DeriveEq, DeriveOrd};

enum Suit: copy {
    Clubs,
    Hearts,
}

impl Eq for Suit = DeriveEq;

impl Ord for Suit = DeriveOrd;

struct Card: copy {
    suit: Suit,
    rank: Int,
}

impl Eq for Card = DeriveEq;

impl Ord for Card = DeriveOrd;

fn order(a: Card, b: Card) {
    match a.cmp(&b) {
        Less => event("less"),
        Equal => event("equal"),
        Greater => event("greater"),
    }
}

fn main() -> Bool {
    let a = Card { suit: Clubs, rank: 9 };
    let b = Card { suit: Hearts, rank: 2 };
    order(a, b);
    order(b, b);
    a != b && a < b && "apple" < "pear"
}
```

```text
outcome: value true
trace: less, equal
```

`DeriveOrd` compares variants in the order they are declared, then fields in order, so every `Clubs` card comes before every `Hearts` one.

### Building values

A derived impl can also build a value. `T { [f]: e }` is a struct of type `T` whose every field is `e`, evaluated once per field with `f` naming that field's type, and `[v] { [f]: e }` is the variant `v` built the same way. `DeriveDecode` below returns, for the variant whose index is the tag, that variant decoded field by field: `f::decode(n)` is `Res`'s `decode` for `Seg`'s first field and `Int`'s for its second. A tag that no variant has reaches the `throw` after the loop.

`comptime match x { [v](p) => e }` runs `e` once, for whichever variant `x` holds, with `p` a borrow of it, so `clone_of` copies any variant without a `_` arm. It sits in a function rather than in `clone` itself: as far as the checker knows, a value an impl's method builds from what `self` holds borrows from it, while a function's result is checked at each call. And `clone` cannot be declared `terminates`: a derived impl calls the same trait on its fields, and the checker does not know that recursion through a type's fields ends.

```weir
trait Decode {
    fn decode(n: usize) -> Self with Throw;
}

impl Decode for Int {
    fn decode(n: usize) -> Int with Throw {
        if n == 2 { throw("bad") } else { 7 }
    }
}

struct Res {
    n: Int,
} drop {
    event("drop")
}

impl Decode for Res {
    fn decode(_: usize) -> Res {
        Res { n: 1 }
    }
}

impl DeriveDecode<T: reflect(Decode)> Decode for T {
    fn decode(n: usize) -> T with Throw {
        comptime for v in variants::<T>() {
            if v.index == n {
                return [v] { [f]: f::decode(n) };
            }
        }
        throw("tag")
    }
}

trait Clone {
    fn clone(&self) -> Self;
}

impl Clone for Int {
    fn clone(&self) -> Int {
        *self
    }
}

impl Clone for Res {
    fn clone(&self) -> Res {
        event("copy");
        Res { n: self.n }
    }
}

fn clone_of<T: reflect(Clone)>(x: &T) -> T {
    comptime match x { [v](p) => [v] { [f]: p.[f].clone() } }
}

impl DeriveClone<T: reflect(Clone)> Clone for T {
    fn clone(&self) -> T {
        clone_of(self)
    }
}

enum Shape {
    Dot,
    Seg(Res, Int),
}

impl Decode for Shape = DeriveDecode;

impl Clone for Shape = DeriveClone;

handler Catch for Throw {
    raise fn throw(m: Str) {
        event(m);
        0
    }
}

fn main() -> Int {
    with Catch;
    let s = Shape::decode(1);
    let c = s.clone();
    match c {
        Dot => 0,
        Seg(_, k) => k,
    }
}
```

```text
outcome: value 7
trace: copy, drop, drop
```

The literal owns the fields it has already built. Try it: make `Int`'s `decode` throw for tag 1. When `Seg`'s second field throws, the `Res` decoded for its first is destroyed before `Catch` runs:

```weir
trait Decode {
    fn decode(n: usize) -> Self with Throw;
}

impl Decode for Int {
    fn decode(n: usize) -> Int with Throw {
        if n == 1 { throw("bad") } else { 7 }
    }
}

struct Res {
    n: Int,
} drop {
    event("drop")
}

impl Decode for Res {
    fn decode(_: usize) -> Res {
        Res { n: 1 }
    }
}

impl DeriveDecode<T: reflect(Decode)> Decode for T {
    fn decode(n: usize) -> T with Throw {
        comptime for v in variants::<T>() {
            if v.index == n {
                return [v] { [f]: f::decode(n) };
            }
        }
        throw("tag")
    }
}

enum Shape {
    Dot,
    Seg(Res, Int),
}

impl Decode for Shape = DeriveDecode;

handler Catch for Throw {
    raise fn throw(m: Str) {
        event(m);
        0
    }
}

fn main() -> Int {
    with Catch;
    match Shape::decode(1) {
        Dot => 0,
        Seg(_, k) => k,
    }
}
```

```text
outcome: value 0
trace: drop, bad
```

`std::codec` is this lesson's derive at full size: `DeriveEncode` and `DeriveDecode` describe a value to whatever handles `Encoder` or `Decoder`, and JSON is one such format. `from_json` reads an object's keys in whatever order they come, since the reader seeks each field by name. A missing `Option` field reads as `None`. A failure is a `DecodeError` that says what was expected and where. Writing fails only for a map whose key JSON cannot say; `Point` has no map, so `expect` it is.

```weir
use std::codec::{Encode, Decode, DeriveEncode, DeriveDecode, to_json, from_json};
use std::string::{println};

struct Point {
    x: i32,
    y: i32,
    label: Option<u8>,
}

impl Encode for Point = DeriveEncode;

impl Decode for Point = DeriveDecode;

fn main() -> Int with Alloc, Panic, Stdout {
    match from_json::<Point>(b"{\"y\": 2, \"x\": 1}") {
        Ok(p) => println(&to_json(&p).expect("text")),
        Err(e) => println(&e),
    };
    match from_json::<Point>(b"{\"x\": 1,\n \"y\": true}") {
        Ok(p) => println(&to_json(&p).expect("text")),
        Err(e) => println(&e),
    };
    0
}
```

```text
{"x":1,"y":2,"label":null}
expected an integer in field `y` at line 2 column 7
outcome: value 0
trace:
```

### Tuples, patterns and `Clone`

A tuple groups a few values without naming a struct for them: `(Int, Bool)` is a type, `(1, true)` its value, and `t.0`, `t.1` its fields. `div_rem` returns two results at once, and `let (q, r) = …` takes them apart; `println` prints a tuple as it is written. A tuple has two to six components, and it is `copy` when they all are, as `t` is here. `let` and `for` take any pattern that matches every value: `for (i, x) in v.iter().enumerate()` binds both halves of each item. `let Some(x) = o;` is refused, since `None` would match nothing.

A pattern also takes a struct apart. `e.hits` cannot move the box out of `e`, as in Rust, because `e` would be left with a hole in it. The pattern `let Entry { key, hits } = e;` moves every field into a binder of its own and consumes `e`; a field it leaves out with `..` is dropped where the block ends. A struct with a `drop` block keeps its fields: its glue has to run on the whole value, so a pattern may copy a `copy` field out of it but moves none.

A struct whose fields need no names is a *tuple struct*, as in Rust: `struct Meters(pub f64): copy;` is built `Meters(2.5)`, read `m.0` and taken apart `let Meters(x) = m;`, its attributes written after its fields. A pattern `&x` matches a borrow and copies what it points to: `for &x in &xs` binds each element itself, not a `&Int`, and `if let Some(&x) = v.get(i)` the element `get` lends, which must be `copy`.

```weir
use std::string::{println};

fn div_rem(a: Int, b: Int) -> (Int, Int) with Panic {
    (a / b, a % b)
}

struct Entry {
    key: Str,
    hits: Box<Int>,
}

fn main() -> Int with Alloc, Panic, Stdout {
    let (q, r) = div_rem(17, 5);
    let t = (q, r);
    println(&t);
    let e = Entry { key: "a", hits: Box::new(3) };
    let Entry { key, hits } = e;
    println(&key);
    t.0 + t.1 + *hits
}
```

```text
(3, 2)
a
outcome: value 8
trace:
```

Try it: replace the pattern with `let hits = e.hits;` and `let key = e.key;`. The checker refuses the first move, ``error[W-Move]: cannot move `Box<Int> in heap` out of field `hits` `` (at `main.weir:17:16`), and names the pattern that does it: ``borrow it, or take the struct apart: `let Entry { hits, .. } = e;` ``.

A value that owns memory is duplicated with `clone`, from `std::clone`'s `Clone`, which every program loads. `clone` asks for `Alloc`: the copy owns memory of its own, in the region the original is in, so pushing onto `b` leaves `a` as it was. A struct whose fields need no capability to drop takes Rust's `#[derive(Clone)]` as a named impl, `impl Clone for Point = DeriveClone;`. `Tag` holds a `String`, so it writes `clone` out: a derive is checked for any number of fields, and a clone that fails after the first would have to free it. std clones the scalars, `Str`, `Option`, `Result`, `String`, tuples, `Box<T>`, `Buf`, `Deque` and `HashMap`, a collection by cloning each element.

```weir
use std::clone::{Clone};
use std::string::{String, println};

struct Tag {
    id: Int,
    name: String,
}

impl Clone for Tag {
    fn clone(&self) -> Tag with Alloc {
        Tag { id: self.id, name: self.name.clone() }
    }
}

fn main() -> Int with Alloc, Stdout {
    let a = String::from_str("ab");
    let b = a.clone();
    b.push_str("c");
    println(&a);
    println(&b);
    let t = Tag { id: 5, name: b };
    let u = t.clone();
    println(&u.name);
    t.id +% u.id
}
```

```text
ab
abc
abc
outcome: value 10
trace:
```

## 17. Checked once, and the tools that show it

Weir checks every function once, by itself, never again for each caller. When a body depends on how a capability behaves, the checker infers a *bound* and holds every call to it. `reserve` keeps a transaction open across `get`, so `get` must not abort there: its bound is `get: tail`. `Defaults` satisfies it; `Strict` does not, and the error is at the call, naming the fact in `reserve` that required it.

```weir
struct Tx: linear {}

fn begin() -> Tx {
    event("begin");
    Tx {}
}

fn commit(tx: Tx) {
    event("commit");
    discard tx
}

fn rollback(tx: Tx) {
    event("rollback");
    discard tx
}

effect Config {
    fallible fn get(key: Str) -> Int;
}

handler Defaults for Config {
    tail fn get(_: Str) {
        8080
    }
}

handler Strict for Config {
    fn get(_: Str) {
        abort(0)
    }
}

fn reserve() -> Int with Config {
    let tx = begin();
    let port = get("port");
    commit(tx);
    port
}

fn main() -> Int {
    with Strict { reserve() };
    with Defaults { reserve() }
}
```

```text
error[R-Bound]: `reserve` holds linear `tx: Tx` across an abort that the `Config` capability
                supplied for `Config` unwinds past (`get: fallible`)
  --> main.weir:42:19
   |
42 |     with Strict { reserve() };
   |                   ^^^^^^^^^
   = guard it with `… on_abort { … }` where it may abort, or consume it before; else `reserve`
     requires `Config.get: tail`
note: R-Edge: `Config.get` may abort, and linear value `tx: Tx` is live and unguarded
  --> main.weir:36:16
   |
36 |     let port = get("port");
   |                ^^^^^^^^^^^
help: guard `tx` with `discard tx` if this aborts
   |
36 |     let port = get("port") on_abort { discard tx };
   |                           ++++++++++++++++++++++++
```

Try it: either guard the `get` with `on_abort { rollback(tx) }`, after which every `Config` handler fits, or delete the `Strict` line. Declaring `#[on_abort = rollback]` on `Tx` does the same: `rollback` then consumes `tx` wherever an abort leaves it open (lesson 8).

The bound is part of `reserve`'s interface, and `weir query row` prints it. Here is the same `reserve`, without `rollback` and `Strict`:

```weir
struct Tx: linear {}

fn commit(tx: Tx) {
    event("commit");
    discard tx
}

effect Config {
    fallible fn get(key: Str) -> Int;
}

handler Defaults for Config {
    tail fn get(_: Str) {
        8080
    }
}

fn reserve() -> Int with Config {
    let tx = Tx {};
    let port = get("port");
    commit(tx);
    port
}

fn main() -> Int {
    with Defaults { reserve() }
}
```

```text
outcome: value 8080
trace: commit
```

```text query row reserve
bound Config: Config { get: tail }
```

The line reads: the capability `reserve` calls `Config` must be a `Config` handler whose `get` is `tail`. Nothing in the signature says so; the checker found it in the body. Change the body and the bound changes with it, and so do the calls the checker accepts.

A `pub fn` declares its bound instead: `pub fn reserve() -> Int with Config { get: tail }`. Its body is checked against the declaration, and so is every call, so the body can change without breaking a caller as long as the declaration does not. A bound follows the effect in the row, `{ op: kind, … }`. The fix for a failing `pub` body is in `reserve`, never in a caller: guard `tx`, or declare the bound the body needs. Try it: declare `{ get: fallible }` instead, and the error is at the declaration (R-Bound).

**Holes.** Write `?name` where you do not know what goes yet. The checker reports the type expected there and the capabilities in scope:

```weir
fn step(_: Int) -> Int with Throw {
    ?next
}

fn main() -> Int with Throw {
    step(1)
}
```

```text
error[W-Hole]: `?next` is an unfilled hole
 --> main.weir:2:5
  |
2 |     ?next
  |     ^^^^^
note: expected type: Int
 --> main.weir:2:5
  |
2 |     ?next
  |     ^^^^^
note: capability in scope: Throw: Throw<Str>
 --> main.weir:2:5
  |
2 |     ?next
  |     ^^^^^
```

**Choices.** `coin()` is a test-only choice: `weir run main.weir` answers `false`, and `weir explore main.weir` (the playground's **Explore** button) runs every combination of answers and schedules and reports each outcome.

```weir
fn main() -> Str with Throw {
    if coin() { throw("unlucky") }
    "lucky"
}
```

```text
outcome: value "lucky"
trace:
```

```text explore
paths: 2 (all), inconclusive: 0
outcome: every path ends in an outcome
  value "lucky": 1 paths
  unwind "unlucky": 1 paths
```

**Traces.** `weir run --coins 0 --trace-steps main.weir` replays one path step by step. A path is named by the indices of its `true` answers, here answer 0, `choice #0`; `weir explore --stop-on-failure main.weir` prints the first failing path's as `coin: 0`. (In the playground, after **Explore**, the **Trace** menu lists the paths it found.) The steps are each `perform`, handler entry, abort, unwind, `resume`, `cancel`, drop and free, at its line and column, indented by call depth. Here is the `unlucky` path:

```text trace 0
    1 1:29             install h0 Throw: Throw
    2 1:29             enter fn main @0
    3 2:8                choice #0 coin = true
    4 2:23               perform Throw.throw -> h0 Throw [raise]
    5 2:23               abort `throw` -> h0 Throw
    6 2:23             unwind-through fn main @0
    7 2:23             outcome unwind "unlucky"
outcome: unwind "unlucky"
trace:
```

Replay the continuation programs of lesson 9 this way to watch `cont k` being captured, parked and resumed.

**Unchecked runs.** `weir run --unchecked main.weir` skips the checker, and so does `weir explore --unchecked` (the playground's **Unchecked** box, for Run, Explore and Trace). A rejected program then runs until the run-time monitor behind its rule fires, which shows what the rule prevents. Every rejection in lessons 8–19 can be run this way.

**Explain.** `weir check --explain <line> main.weir` (the playground's **Explain** button, at the cursor's line) prints what the checker believed at that line, per function instance: which values were live, who owned them, which capabilities were in scope with which bounds, the edges of each expression, and the summary each call used. When a diagnostic surprises you, explain its line.

**Types and interfaces.** `weir query type <line:col> main.weir` prints the type of the expression there, and `weir interface main.weir` (the playground's **Interface** button) prints every item's interface at once: a function's limit and summary, a handler's answer and resume. The playground's editor shows the same on hover, and jumps to a name's declaration, in whichever file it is. An editor running `weir lsp` jumps there too, completes names as you type, and on hover shows what you would write: a local as `name: Type`, a function as its signature with its doc comment. These are the facts the checker publishes about each function; the limits above are among them. `weir interface main.weir > main.iface` saves the published interface, and `weir interface --check main.iface main.weir` fails when a `pub` item's signature changes or its body needs more than the saved interface declares; a body that needs less is listed as narrowable.

A function states the facts its body needs of its arguments, `pub` or not. `pick` indexes a `Buf` with no `Panic` in its row, so it needs `i < v.len`, and declares it with `requires`; without the line, the checker reports the index and offers it. The interface lists the requirement, and the call in `main` must meet it, here with the `if`:

```weir
use std::buf::{Buf};

fn pick(v: &Buf<Int>, i: usize) -> Int requires i < v.len() {
    v[i]
}

fn main() -> Int with Alloc {
    let v = Buf::new();
    v.push(3);
    v.push(4);
    if 1 < v.len() { pick(&v, 1) } else { 0 }
}
```

```text
outcome: value 4
trace:
```

```text interface
fn main[Alloc: Alloc]() -> Int
  bound Alloc: Alloc { alloc: tail } any movable forget shared portable row {heap, block, halt}

fn pick(v: &Buf<Int>[_], i: usize) -> Int requires i < v.len
```

The words after `main`'s bound say what else it relies on in its `Alloc`: `any`, no operation moves the task to another thread; `portable`, the capability may be used from another thread (lesson 14); `movable` and `forget`, the handler's state may be relocated and need not be destroyed; and `row {heap, block, halt}`, the ground atoms its clauses may themselves reach: allocating from the heap, blocking, and halting the process when memory runs out. A bound in lesson 18 adds `quiet`: no clause reaches a point where another task may run. The `[_]` after `Buf<Int>` is the buffer's region, here the caller's (lesson 11).

With `Panic` in its row, `v[i]` is the checked form and `pick` needs no fact. Without the `if`, the call in `main` is rejected by R-EntryFact, the rule that a call establishes what its callee requires at entry: the facts at the call do not entail `i < v.len`.

**Core W and native code.** `weir elaborate main.weir` (the playground's **Core W** button) prints what your program means with nothing implicit: every capability passed as an argument, every destruction written as `destroy`, every unwind guard spelled out. `weir build --emit-llvm main.weir` (**LLVM IR**) prints the native code a program inside the native slice lowers to, and `weir build main.weir -o prog` compiles it with `clang` into an executable, which writes what the program writes (lesson 1).

**Measuring native code.** The interpreter's speed says nothing of the binary's, so measure a build of `weir build -O`. `weir build -O --remarks main.weir` names each loop the vectorizer met, at its line (`main.weir:4:5: remark: vectorized loop (vectorization width: 4, interleaved count: 2)`), and `weir build -O -g main.weir -o prog` adds DWARF line tables in Weir lines: after `perf record ./prog`, `perf annotate --stdio` shows each instruction of a hot function under the Weir line it came from, where without `-g` a profile names only the function (docs/idioms.md §25). A hot helper such a profile shows as a call of its own may be written `#[inline]` (or `#[inline(always)]`, `#[inline(never)]`), a hint only `weir build -O` reads, kept when a second measurement shows it pays (docs/idioms.md §30).

**Files.** A program may be several files: a module is a file saved beside `main.weir` (lesson 18). (In the playground, **+ File** adds one, a lesson's module files open as tabs with its program, and share links carry every file.)

## 18. Modules and packages

A file is a module, named by its file stem: `util.weir` is module `util`. The file you run is the root module. `use util;` lets the root write `util::origin()`; `use util::{Point, shift};` brings `Point` and `shift` into scope unqualified. Module files are found next to the file you run, and each is loaded once. Below, a block headed `util.weir` is a file to save beside `main.weir` (in the playground, a tab).

```weir util.weir
pub struct Point: copy {
    pub x: Int,
    pub y: Int,
}

pub fn origin() -> Point {
    Point { x: 0, y: 0 }
}

pub fn shift(p: Point, by: Int) -> Point with Panic {
    event("shift");
    Point { x: p.x + by, y: twice(p.y + by) }
}

fn twice(n: Int) -> Int with Panic {
    n * 2
}
```

```weir
use util;
use util::{Point, shift};

fn main() -> Int with Panic {
    let p: Point = util::origin();
    let q = shift(shift(p, 1), 2);
    event("done");
    q.x + q.y
}
```

```text
outcome: value 11
trace: shift, shift, done
```

Only `pub` items are visible outside their module. `twice` has no `pub`, so `shift` may call it and `main` may not.

Try it: return `util::twice(q.x)` from `main`. The error is at the call: ``error[S-Name]: `twice` is private`` (at `main.weir:8:11`). Adding `twice` to the `use` list is the same error, at the `use`.

A struct's fields are private to its module too, unless marked `pub`, as in Rust. `Point`'s `x` and `y` are `pub`, so `main` reads `q.x`. A field without `pub` is its module's alone: another module cannot read, assign or borrow it, or name it in a struct literal or pattern (a pattern ends with `..` instead), and cannot build the struct with a literal at all, so whatever the fields promise (a capacity, a sorted order, a count) holds wherever the struct goes. The module hands out what callers may see through `pub` methods, and builds values in its `pub` functions, as `origin` does.

Try it: remove `pub` from `y`. `main` can no longer read it: ``error[S-Name]: field `y` of `Point` is private to module `util` `` (at `main.weir:8:13`).

A path with more segments names a file in a directory: `use dev::meter::{Sensor, sample};` loads `dev/meter.weir`. A program's own items keep their names, and an item of another module is named for its module inside the checker: `sample` in `dev/meter.weir` is `sample__dev__meter` in the elaborated Core W and in committed `.iface` files (below). Diagnostics, `weir interface`, `weir query` and the editor name it as the file they are about writes it: `sample` in a file with this `use` line, else by its path, `dev::meter::sample`.

Lesson 17 showed that a `pub fn` declares its bounds instead of having them inferred. Across modules that is required: only `pub` items are visible, so a function another module calls always has a declared signature, and no inference crosses a module boundary. `sample` holds a linear `Lease` across `read`, so `read` must not abort there, and `sample` says so in its row: `with Sensor { read: tail }`.

```weir dev/meter.weir
struct Lease: linear {}

fn take() -> Lease {
    event("take");
    Lease {}
}

fn give(l: Lease) {
    event("give");
    discard l
}

pub effect Sensor {
    fallible fn read() -> Int;
}

pub fn sample() -> Int with Sensor {read: tail} {
    let l = take();
    let v = read();
    give(l);
    v
}
```

```weir
use dev::meter::{Sensor, sample};

handler Fixed(v: Int) for Sensor {
    tail fn read() {
        self.v
    }
}

fn main() -> Int {
    with Fixed(7) { sample() }
}
```

```text
outcome: value 7
trace: take, give
```

```text query row dev::meter::sample
bound Sensor: dev::meter::Sensor { read: tail } any
```

`weir query row` prints the bound callers are checked against. `any` is a `pub` function's default (lesson 17 read it in an interface): no use of `Sensor` moves the task to another thread.

Try it: delete `{read: tail}` from `sample`. Without the `pub`, the checker would infer the same bound. With it, the body needs more than the signature declares:

``error[R-Bound]: `dev::meter::sample` is `pub`, and its body needs `Sensor.read: tail` `` (at `dev/meter.weir:17:29`), which goes on: ``guard `l` (`… on_abort { … }`), or declare `with Sensor {read: tail}`, which excludes callers that supply a `fallible` `read` ``,

with the note ``note: `Sensor.read: tail` required: R-Edge: `Sensor.read` may abort, and linear value `l: dev::meter::Lease` is live and unguarded `` (at `dev/meter.weir:19:13`). Positions in a module file are that file's: `dev/meter.weir:17:29` is the row of `sample`.

A trait's `impl` belongs to the module of the trait or of the type, so a program has one place to look for it. `pets.weir` declares `Dog` and implements `Describe` for it; the root implements it for its own `Cat`.

```weir shape.weir
pub trait Describe {
    fn describe(&self) -> Str;
}

pub fn speak<T: Describe>(x: &T) {
    event(x.describe())
}
```

```weir pets.weir
use shape::Describe;

pub struct Dog: copy {}

impl Describe for Dog {
    fn describe(&self) -> Str {
        "woof"
    }
}
```

```weir
use shape::{Describe, speak};
use pets::Dog;

struct Cat: copy {}

impl Describe for Cat {
    fn describe(&self) -> Str {
        "meow"
    }
}

fn main() {
    speak(&Dog {});
    speak(&Cat {});
}
```

```text
outcome: value ()
trace: woof, meow
```

Try it: move `impl Describe for Dog` out of `pets.weir` and into `main.weir`, above `struct Cat`. Neither `Describe` nor `Dog` is declared in `main.weir`: ``error[S-Coherence]: `impl Describe for Dog` must be written in the module of `Describe` or of `Dog` `` (at `main.weir:4:1`).

A directory holding a `weir.pkg` file is a package. Its first line is `package <name>`, the name an identifier. A line `unsafe <module>` lets that module's file contain `unsafe` blocks (lesson 19). Each file of a program, the one you run and each module it loads, belongs to the nearest ancestor directory holding a `weir.pkg`, so a module can be in another package than the file that `use`s it and follows that package's rules; a file outside every package has no committed interface to check. A package's files find their modules from the package's directory, not from the file you run, so a package behaves the same in every program that uses it.

Each module file in a package commits its `pub` interface beside it: `util.weir` has `util.iface`. The `.iface` file starts with a few `#` lines saying what it is, then holds one entry per `pub fn` and `pub const`: its signature, then its bound rows and scheduling point, as `weir interface` prints them but with every item under its Core W name (`origin__demo__util` for `origin` of module `util` in package `demo`, `Buf__std__buf`), which is what the checker matches entries by, whichever file reads them; anything else in it (a second entry for an item, a comment of your own, a reordered entry) is an error, so the file shows what the checker compares. An entry without `pub` in front is the row of code that runs for others without a call by name: `drop Conn__demo__util[Log: Log]` for a type whose `drop` block takes `Log` (lesson 7), `handler …[Stdout: Stdout] for …` for a `pub` handler or an impl that prints. A module with nothing of either sort needs no `.iface`, and one that once had some keeps a file whose header says it commits nothing. `weir interface --bless main.weir` writes the `.iface` files of `main.weir`'s package from the current program and names each one it writes (`wrote util.iface`), whether or not the file has a `main`; another package's `.iface`, a dependency's, is that package's to bless, so the command writes none of them and names the one to run there instead. A committed entry is the `pub fn`'s declaration: callers are checked against the entry, not against the body. A body edit that needs less than the entry declares is accepted, and `weir interface --check` lists it as narrowable; one that needs more is an R-Interface error at the item (R-Interface holds a `pub` item to its committed entry). Every command loads another package's modules whole, bodies included, so `weir check` reports of a dependency what `weir run` would refuse the program for. Only the standard library is read by `weir check` as a header, its entries and no bodies (lesson 21). `weir check --lib` checks a package file that has no `main`; without the flag, `weir check` says the file is a library module and names it.

```weir
use util;

fn main() -> Int with Panic {
    util::shift(util::origin(), 3).x
}
```

```text interface
fn main[Panic: Panic]() -> Int
  bound Panic: Panic { panic: terminal } any quiet movable forget shared portable row {heap, block, io, halt}

fn util::twice[Panic: Panic](n: Int) -> Int
  bound Panic: Panic
  aborts: Panic.panic
  scheduling point: Panic not quiet

pub fn util::origin() -> util::Point

pub fn util::shift[Panic: Panic](p: util::Point, by: Int) -> util::Point
  bound Panic: Panic any
  aborts: Panic.panic
  scheduling point: Panic not quiet
```

`weir interface` names items as you write them in `main.weir`, as messages do. In a package, `util.iface` commits the two `pub fn` entries under their Core W names, which carry the package's name too (`origin__demo__util` in package `demo`, below). `util::twice` is private and `main` is not `pub`, so neither is committed.

Change a `pub` signature and the committed file no longer matches. Here `origin` gains `with Panic` in `util.weir`, in package `demo` (a package's items are named with its name: the message says `demo::util::origin`, and `util.iface` records it as `origin__demo__util`). Beside an R-UnusedCap error, since `origin` never panics, the check prints:

```
error[R-Interface]: `demo::util::origin`'s signature differs from its entry in `util.iface`
 --> util.weir:6:1
  |
6 | pub fn origin() -> Point with Panic {
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
7 |     Point { x: 0, y: 0 }
8 | }
  | ^
  = `- pub fn demo::util::origin() -> demo::util::Point`,
    `+ pub fn demo::util::origin[Panic: Panic]() -> demo::util::Point`,
    `+   bound Panic: Panic any`; `weir interface --bless main.weir` rewrites it
```

`weir check` and `weir run` both stop at the item (R-Interface) until `weir interface --bless` rewrites `util.iface` to the new signature, which then goes into review with the edit.

A `///` line documents the item, method, op, field or variant after it, and `//!` lines at the top of a file document the module, in Markdown, as in Rust; `[shift]` or ``[`Point`]`` in one links to that item. They are comments to the checker. `weir doc` writes your package's API reference from them: each `pub` item's declaration as `weir fmt` writes it, its doc comment, and for a `pub fn` the lines of its committed `.iface` entry, the facts its callers are checked against (`weir doc --out ref` writes Markdown and HTML pages into `ref/`; without `--out` it prints the Markdown). The editor's hover shows an item's doc comment too.

One first segment is reserved: `use std::…` names the standard library built into `weir` (lesson 21), whatever directories sit beside your program. A package of your own named `std` cannot be reached that way, and loading one of its modules beside the standard library's module of the same path (`std::map`) is an S-Module error (S-Module: a `use` path names one loadable file).

### Dependencies

A package uses another package by naming it in its `weir.pkg`, one `dep` line each. Package `geometry`, in a directory of its own, has `area.weir` with `pub fn square(side: Int) -> Int with Panic`; package `units` lives in a git repository and has `convert.weir` with `pub fn cm(m: Int) -> Int with Panic`. Package `shop` depends on both:

```
package shop
dep geo path ../geometry with { Panic }
dep units git https://example.com/units.git rev c7aeedb394135fa70097bc47b6390e3319f350ca with { Panic }
```

A dependency is identified by where it comes from: a directory, relative to `shop`'s, or one commit of a repository, written in full. There are no version ranges and no registry, so nothing is chosen for you and nothing moves until you edit the line. The first word after `dep` is `shop`'s own name for the dependency, and its `use` paths start with it:

```
use geo::area::{square};
use units::convert::{cm};

fn main() -> Int with Panic {
    square(cm(2))
}
```

`geo` is only an alias: messages and interfaces still call the item `geometry::area::square`, the name its own package gives it, so its committed `.iface` is the same in every program that uses it. A file in a package reaches another package only through a `dep` line; a `use` that lands in a directory with its own `weir.pkg`, or that names a package beside yours (`use geo::…` with `../geo` holding a `weir.pkg`) without a `dep` line, is S-Module, and the message names the `dep` line to add.

`weir fetch`, run in `shop`, clones each git dependency at its commit into a cache (`$WEIR_HOME`, else `$XDG_CACHE_HOME/weir/deps`, else `~/.cache/weir/deps`) and writes `weir.lock`, which pins each one by a hash of its files:

```
fetched units https://example.com/units.git rev c7aeedb394135fa70097bc47b6390e3319f350ca
wrote weir.lock
```

```
# weir.lock: the git packages of this package's dependency graph, written by `weir fetch`
units git https://example.com/units.git rev c7aeedb394135fa70097bc47b6390e3319f350ca hash sha256:6d912a027ec62ae42733a01ea234f821442a7440982a151251cf34339fabd926
```

Commit the lockfile, in a library as in an application. `weir fetch` is the only command that touches the network: `check`, `run` and `build` read the cache and the lockfile, and a dependency that is not fetched or not pinned is an error (R-Lock: a git dependency is read only as the lockfile pins it) until `weir fetch` runs again. `weir fetch --locked` fetches only what the lockfile pins and fails, writing nothing, when the manifest has moved; it is what CI runs. A package is pure source: nothing a dependency wrote runs while you check or build. `weir run main.weir` then prints:

```
outcome: value 40000
trace:
```

The `with { Panic }` at the end of each `dep` line is a *ceiling*: the effects that the code the dependency lets you run may name in its rows, checked against what it declares and the `.iface` entries it commits. That is its `pub` functions, and what runs without a call by name: the `drop` block of a value it hands you, an impl, a `pub` handler, a boxed closure. A dependency whose next commit starts taking `Alloc`, or reaches the network or foreign code, no longer checks, and the error names the item and the effect. Try it: change `geo`'s ceiling to `with {}`, which admits nothing. `square` takes `Panic`:

```
error[R-Ceiling]: `geometry::area::square` takes `Panic`, outside the ceiling `with {}` that
                  `weir.pkg` gives dependency `geo`
 --> ../geometry/area.weir:1:1
  |
1 | pub fn square(side: Int) -> Int with Panic {
  | ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
2 |     side * side
3 | }
  | ^
note: the ceiling of dependency `geo`: widen it here, or narrow the dependency
 --> weir.pkg:2:1
```

A ceiling names each effect by its path from the root, as a `use` would (`std::net::Net`), and a prelude effect bare (`Alloc`, `Panic`); it admits what each includes: `with { Alloc }` admits `Free`. A trait is an effect (lesson 16), so a trait bound counts too: a generic container whose `pub fn get<K: Hash + Eq>` takes its key's `Hash` and `Eq` needs `with { Alloc, std::cmp::Hash, std::cmp::Eq }`, and without them every such function is an R-Ceiling error naming `std::cmp::Hash`. A bare `Hash` would name no prelude effect, so it is an S-Name error at the `dep` line, which says to name it by its path. Effects the dependency declares itself are admitted, since you choose their handlers, except a foreign effect (lesson 19), whose C library the root links in: its ceiling lists it by path like any other. A `dep` line without a ceiling admits everything.

`unsafe` code in a dependency is opted into, too. If `geometry`'s manifest gains the line `unsafe area`, `shop` no longer checks until its `dep` line says `unsafe` before the ceiling, `dep geo path ../geometry unsafe with { Panic }`:

```
error[R-UnsafeDep]: dependency `geo` (package `geometry`) permits `unsafe` in its modules `area`
 --> weir.pkg:2:1
  = accept them by writing `unsafe` after its `dep` line's source, before any `with`
```

A package that depends on itself through `dep` lines (R-DepCycle), two packages of one name in one program (R-DepName) and a source that holds no package (R-DepSource) are errors at the manifest line too.

## 19. Foreign code

An `extern "C" fn` has a body written in Weir that stands in for the foreign code: its *model*. `weir run`, `weir explore` and the playground run the model; `weir build` runs it too, unless the extern names a C symbol with `link`, which this lesson ends with. The lesson first shows what is checked either way: the trust boundary an extern declares, the rows the checker holds its callers to, and what may cross a foreign frame (R-FFI-Unwind).

`extern "C" fn` declares a function that foreign code will implement. Weir cannot see what foreign code does, so the declaration says it: `with { … }` after the signature is the extern's row, the effects the foreign code may use. Weir trusts that row, and every limit that reaches a call uses it; because it is a trust assertion, a package declares one only in a module its `weir.pkg` permits `unsafe` in (S-Unsafe, the rule for where `unsafe` forms may be written). The block after the row is the *modelled foreign code*. The interpreter runs it as the call, in a frame marked foreign, and the checker types it as a body that holds no capabilities.

```weir
extern "C" fn mix(a: Int, b: Int) -> Int with {} {
    event("in C: mix");
    a +% b
}

fn render(sample: Int) -> Int within realtime {
    mix(sample, 1)
}

fn main() -> Int {
    event("before");
    let out = render(41);
    event("after");
    out
}
```

```text
outcome: value 42
trace: before, in C: mix, after
```

`with {}` says `mix` allocates nothing, blocks on nothing and panics on nothing, so `render` may call it under `realtime` (lesson 13). The trace shows the modelled body running as the call. The body cannot use what it does not hold: a `new` in it is ``S-Cap: no `Alloc` capability in scope``, even under `with { Alloc }`.

Try it: delete `with {}`. An extern with no declared row may do anything: a call of it, and of any function that may reach one, has the ground atom `foreign`, which a limit admits only when its `ground` names it, and `realtime`'s does not (R-NoAmbient: code reaches the outside world only through what its row names). It reaches through `pub` functions too, and `weir interface` prints `runs foreign code` on each:

```weir
extern "C" fn mix(a: Int, b: Int) -> Int {
    event("in C: mix");
    a +% b
}

fn render(sample: Int) -> Int within realtime {
    mix(sample, 1)
}

fn main() -> Int {
    render(41)
}
```

```text
error[R-Residual]: the residual row of `render` contains `foreign`, which `realtime` excludes
 --> main.weir:7:5
  |
7 |     mix(sample, 1)
  |     ^^^^^^^^^^^^^^
note: `render` runs within `realtime` here
 --> main.weir:6:38
  |
6 | fn render(sample: Int) -> Int within realtime {
  |                                      ^^^^^^^^
```

An extern may take a callback, which the foreign code calls back into Weir. The callback can panic, and a panic under a recovering handler is an abort edge: it unwinds every frame between the `panic` and the `with`. A plain `"C"` frame cannot be unwound. C code has no destructors to run and no landing pads; an unwind through it skips whatever cleanup C had pending. So a callback passed to `extern "C"` must have no abort edge (R-FFI-Unwind, the rule for what may cross a foreign frame):

```weir
extern "C" fn for_each(n: Int, f: fn(Int)) {
    for i in 0..n {
        f(i);
    }
}

fn visit(i: Int) with Panic {
    if i == 2 { panic("bad item") }
    event("visited");
}

handler CatchPanic for Panic {
    fn panic(m: Str) {
        event(m);
        -1
    }
}

fn main() -> Int {
    with CatchPanic;
    for_each(4, |i: Int| visit(i));
    0
}
```

```text
error[R-FFI-Unwind]: callback `f` passed to extern "C" `for_each` may abort
  --> main.weir:21:5
   |
21 |     for_each(4, |i: Int| visit(i));
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
   = an A edge cannot cross a plain "C" frame (declare "C-unwind")
```

`weir run --unchecked` skips the checker, and the interpreter's foreign-unwind monitor catches the panic in the act of crossing `for_each`'s frame, after two items were visited:

```text unchecked
violation[foreign-unwind]: abort `panic` crossed the frame of extern "C" `for_each` at 8:23
trace: visited, visited
```

`extern "C-unwind"` declares foreign code compiled to be unwound through, as Rust's ABI of the same name is. Change the ABI and the program runs:

```weir
extern "C-unwind" fn for_each(n: Int, f: fn(Int)) {
    for i in 0..n {
        f(i);
    }
}

fn visit(i: Int) with Panic {
    if i == 2 { panic("bad item") }
    event("visited");
}

handler CatchPanic for Panic {
    fn panic(m: Str) {
        event(m);
        -1
    }
}

fn main() -> Int {
    with CatchPanic;
    for_each(4, |i: Int| visit(i));
    0
}
```

```text
outcome: value -1
trace: visited, visited, bad item
```

The panic at item 2 unwound through `for_each`, item 3 never ran, and the `with` gave `CatchPanic`'s `-1`.

Try it: in the `"C"` program, delete `CatchPanic` and give `main` the row `with Panic`. The root's `Panic` handler halts the process and unwinds nothing (lesson 8), so the callback has no abort edge and plain `"C"` is accepted: `outcome: halt "bad item" at 8:17`, `trace: visited, visited, fatal:bad item`.

No ABI admits a suspension. A continuation cannot capture a C stack, so a callback that may suspend (lesson 9) is rejected under `"C-unwind"` too: ``R-FFI-Unwind: callback `f` passed to extern `for_each` may suspend; an S edge cannot cross a foreign frame``.

### Calling C

`link "sym"` in the row's place makes an extern call the C symbol `sym` in a `weir build` binary. The block stays its model, which the checker judges and `weir run` runs, so a program means the same under both:

```weir
extern "C" fn c_strlen(s: Str) -> usize link "strlen" {
    s.len()
}

fn main() -> usize {
    c_strlen("naïve") +% c_strlen("C")
}
```

```text
outcome: value 7
trace:
```

`weir build` calls libc's `strlen`: `weir build --emit-llvm` shows `declare i64 @strlen(ptr)` and `call i64 @strlen(ptr …)`, a `Str` passed as the address of its bytes, which end in a NUL. The binary prints `outcome: value 7` too under `WEIR_RT=--report`. If the model and the C function disagree, the two runs differ; the verdict never does, because the checker reads only the model. libc and libm are always linked; another library is `weir build --link-lib <name>`.

A linked extern is pure: `link` declares its row `{}` (a trust assertion, so `unsafe` in a package module, S-Unsafe). Foreign code that blocks, allocates or keeps state is authority, which the last section of this lesson gives a capability of its own. Its signature is C's (W-Link): it is `"C"`, takes integers, floats, `Bool`, `Str` (`const char *`), pointers (`&`, `&mut` or `Ptr`) to integers, floats, `[u8; N]` and arrays of those, and the views and `Option`s below, and returns an integer, a float, `Bool`, `()` or a pointer into foreign memory (below). Weir's `char` is no C `char`: it is a 4-byte Unicode scalar value, and a C `char` is a byte, `i8` or `u8`.

A slice crosses as C passes one, its address then its length, so a C function whose pointer parameter is followed by its length takes a `&[u8]` (or a `&[T]` of numbers) in their place:

```weir
extern "C" fn c_strnlen(s: &[u8]) -> usize link "strnlen" {
    s.find_byte(0) ?? s.len()
}

fn main() -> usize {
    c_strnlen(b"hey") +% c_strnlen(b"tab\there")
}
```

```text
outcome: value 11
trace:
```

C's `strnlen(s, maxlen)` gets the view's bytes and its length, so it never reads past them. A pointer C hands back points into memory no Weir region owns: its type is `Ptr<T> in foreign`, which only `unsafe` reads through, and `Option<Ptr<T> in foreign>` when C may return null, `None` standing for it. A pointer parameter C accepts null for is an `Option` likewise. In a model, `ptr_from_addr(a)` makes such a pointer; `weir run` holds no memory C owns, so a model hands these out as opaque handles and never reads through them.

Writing the signatures by hand is where mistakes hide: `weir bind --sym strnlen,memchr string.h` prints each function's declaration from the C header, in Core W and in types of C's own widths (`Ptr[foreign] u8`, Core W's `Ptr<u8> in foreign`, for a pointer to bytes) with a stub model that never returns, ready to refine to a slice or an `Option` and to give a model; `weir bind --check prog.weir string.h` compares each `link` extern of a program with the header by how C passes each value, and reports a declaration whose integer width, signedness or pointer-ness differs (docs/commands.md).

std's own unsafe code is surface code too: `std::buf`'s `Buf` is built over raw pointers, in `unsafe { … }` blocks, and the interpreter's `raw` monitor checks those accesses at run time. Inside such a block the raw built-ins are spelled as in Core W (`alloc_raw::<u64>(n)`, `ptr_write`, `ptr_read`, `free_raw`), and nothing is destroyed implicitly: a value that must be destroyed there is destroyed by a written `destroy` or `on_abort` (S-Unsafe). The manifest decides which modules may contain `unsafe`: in a package, a file's `unsafe` block or extern row is S-Unsafe unless its `weir.pkg` has the line `unsafe <module>` naming that file's module (lesson 18), as std's own `weir.pkg` names `buf`; the prelude is exempt.

### Calling a C library

A C library that blocks, allocates or keeps state between calls has *authority*, and in Weir authority is a capability. Such a library is a **foreign effect**: an ordinary `effect` whose operations are the library's calls, one handler that calls C, and one that simulates it. libc's temporary files make one: `tmpfile` opens a file, `fputs` writes to it, `ftell` says where it stands, `fclose` closes it, and each may block on the disk.

```weir
struct Pos: forget {
    n: i64,
}

enum File: linear {
    Lib(Ptr<u8> in foreign),
    Sim(Box<Pos> in heap),
}

effect Stdio {
    fn tmp() -> Option<File>;
    fn puts(f: &mut File, s: Str) -> i32;
    fn tell(f: &File) -> i64;
    fn close(f: File) -> i32;
}

extern "C" fn c_tmpfile() -> Option<Ptr<u8> in foreign> with {block} link "tmpfile";

extern "C" fn c_fputs(s: Str, f: Ptr<u8> in foreign) -> i32 with {block} link "fputs";

extern "C" fn c_ftell(f: Ptr<u8> in foreign) -> i64 with {block} link "ftell";

extern "C" fn c_fclose(f: Ptr<u8> in foreign) -> i32 with {block} link "fclose";

handler StdioLib: link for Stdio with Alloc in heap {
    fn tmp() {
        c_tmpfile().map(|p| Lib(p))
    }
    fn puts(f: &mut File, s: Str) {
        match f {
            Lib(p) => c_fputs(s, *p),
            Sim(_) => -1,
        }
    }
    fn tell(f: &File) {
        match f {
            Lib(p) => c_ftell(*p),
            Sim(_) => -1,
        }
    }
    fn close(f: File) {
        match f {
            Lib(p) => c_fclose(p),
            Sim(_) => -1,
        }
    }
}

handler StdioSim: model for Stdio with Alloc in heap {
    fn tmp() {
        if coin() { None } else { Some(Sim(new Pos { n: 0 })) }
    }
    fn puts(f: &mut File, s: Str) {
        match f {
            Lib(_) => -1,
            Sim(b) => {
                b.n +%= s.len().wrap::<i64>();
                1
            },
        }
    }
    fn tell(f: &File) {
        match f {
            Lib(_) => -1,
            Sim(b) => b.n,
        }
    }
    fn close(f: File) {
        match f {
            Lib(_) => -1,
            Sim(_) => 0,
        }
    }
}

fn main() -> Int with Stdio {
    let Some(f) = tmp() else {
        event("no temporary file");
        return -1;
    };
    puts(&mut f, "hello, ");
    puts(&mut f, "world");
    let at = tell(&f);
    close(f);
    event("closed");
    Int::from(at)
}
```

```text
outcome: value 12
trace: closed
```

Each extern declares its row before `link`, `with {block}`, and ends in `;` instead of a model: a linked extern with a non-empty row has authority, and only a `link` handler's clauses call it (W-Link). `StdioLib: link` is that handler. Its clauses are the only code that reaches C, and the effect's operations are the only way to reach its clauses. `StdioSim: model` stands in for it under the interpreter. Neither has fields or type parameters, because the root installs them with no arguments: their rows name only what the root itself has (`Alloc in heap` here), and each operation is a plain call (W-Root).

`main` asks for `Stdio` in its row, as it asks for `Alloc`, and the root supplies it: `weir build` installs `StdioLib`, so the binary calls libc, and `weir run`, `weir explore` and the playground install `StdioSim`. The checker judges `main` once against both handlers' declarations, whichever is installed (the capability's row, `{heap, block, halt, Alloc}`, joins both handlers' `Alloc` and the `block` of `StdioLib`'s externs), so the verdict never depends on the build. A model keeps what it simulates where C keeps its state, behind the handle an operation returns: a `File` is libc's `FILE *` when `StdioLib` made it and a box of the model's when `StdioSim` did, and each handler answers the other's handles as a closed file would. `File` is `linear`, so every path closes it.

`tmpfile` can fail, so the model's `tmp` asks `coin()`, and `weir explore` walks both answers. A native run's outcome must be one of these:

```text explore
paths: 2 (all), inconclusive: 0
outcome: every path ends in an outcome
  value 12: 1 paths
  value -1: 1 paths
```

Try it: call `c_fclose(p)` from a function of your own. Only a `link` handler may: ``W-Link: `c_fclose` has authority, so it is called only in a `link` handler``, and code reaches it through its foreign effect's ops, which the root supplies. Install the linked handler yourself, `with StdioLib { … }` in a `main` that has `Alloc in heap` but not `Stdio`: ``W-Root: `StdioLib` is a `link` handler, which only the root installs``, and the message says to name its effect in `main`'s capabilities, or install its model or a handler of your own. Installing `StdioSim` that way is accepted and gives the same `outcome: value 12`: any handler of `Stdio` but the linked one is an ordinary handler, so a test installs the model, or a mock of its own that fails `puts` on purpose, around the code it tests. And hand `Stdio` to a function with the row `within realtime with Stdio`: ``R-BoundSupply: `shut` runs within `realtime`, but the `Stdio` capability supplied for `Stdio` has clause row {heap, block, halt, Alloc}; {heap, block} is not within `realtime` ``. The `block` that `fputs` declares follows the capability wherever it goes.

`examples/ffi/sqlite/` does the same for SQLite. The module `sqlite3.weir` declares the effect `Sqlite` (`open`, `prepare`, `bind_int`, `bind_text`, `step`, `column_int`, `column_text`, `finalize`, `close`), its externs and both handlers, and `sqlite.weir` is a program that `use`s it. Its connection and statements are linear, so every statement is finalized and the connection closed on every path, and its transaction is a linear `Tx` whose `on_abort` consumer rolls it back: the second transaction inserts an id the first one took, so it is rolled back. `weir build -O examples/ffi/sqlite/sqlite.weir --link-lib sqlite3 -o sqlite && ./sqlite` runs against the real library and prints `first: committed`, `second: rolled back (UNIQUE constraint failed: t.id)`, `1 ada`, `2 brian` and `3 grace`, as `weir run` does against the model; the model may also answer an insert with SQLITE_BUSY, so `weir explore` walks 12 paths, 3 ending `value 3`, 3 `value 2` and 6 `value 0`. Delete a `finalize` and the program no longer checks: ``R-Linear: linear value `s: sqlite3::Stmt` is not consumed before its scope ends``.

In a package, a foreign effect's externs and handlers usually live in a dependency of their own, as a Rust `-sys` crate does. Their rows are trust assertions, so their module is listed `unsafe` in that package's `weir.pkg` (S-Unsafe); a `pub fn` naming the effect in its row is bounded by its depender's `dep … with { … }` ceiling like any other effect (R-Ceiling, lesson 18).

## 20. One server, two runtimes

A server is one program with two runtimes underneath it. This lesson runs one HTTP server on two: a blocking runtime, where a connection holds an OS thread and each operation is a system call, and an evented one, where a connection is a task frame that suspends while the kernel works. The server's source is the same in both. Only the handler of one effect changes, and std has both: `std::net::Blocking` and `std::net::Evented`.

The library, `http.weir`, serves a connection with `serve(s)` and accepts connections with `acceptor(l, left)`: while an admission is left in the counter `left`, it takes the next connection on the listener `l` and moves it into a task of its own, which serves it. A failed accept does not stop the acceptor: std's `l.accept_retrying(until)` tries again, at once when the queued connection itself failed (`ConnectionAborted`), and otherwise after a wait that doubles from 5 ms to 1 s; it answers an error only when the listener is shut down or the executor stops. `TooManyOpenFiles` (`EMFILE`) is the usual case, when a flood of idle connections has used up the process's descriptors, and the server takes the next connection once some close. Neither knows about threads or event loops: they perform std's `Net` and nothing else.

| method (op) | kind | what it does |
|---|---|---|
| `Listener::bind(addr: SocketAddr, backlog: Int) -> Result<Listener, ErrorKind>` (`listen_errno`) | `once` | opens a listener (the demo's `main` opens it inside the executor's `with`) |
| `l.accept(until: Option<Instant>) -> Result<Socket, ErrorKind>` (`accept_errno`) | `once` | takes the next connection on the listener `l`; `until` is the instant to give up at (`TimedOut`), `None` never, here and below |
| `s.recv(b: &mut [u8], until) -> Result<usize, ErrorKind>` (`recv_errno`) | `once` | reads into `b` |
| `s.send(b: &[u8], until) -> Result<usize, ErrorKind>` (`send_errno`) | `once` | writes from `b` |
| `s.send_all(b: &[u8], until) -> Result<Unit, ErrorKind>` | (over `send`) | sends until all of `b` is gone: `WriteZero` when a send moves nothing |
| `s.recv_exact(b: &mut [u8], until) -> Result<Unit, ErrorKind>` | (over `recv`) | reads until `b` is full: `UnexpectedEof` when the peer closes first |
| `s.shutdown(how: Shutdown) -> Result<Unit, ErrorKind>` (`shutdown_errno`) | `once` | ends one direction of the connection or both: the server ends its own after its last reply, and reads on to the client's end, so that the reply is not lost to a reset |
| a `Listener`'s or `Socket`'s drop, or `s.close()` (`close_errno`) | `linear` | closes the descriptor, its answer dropped by the drop and answered by `close` (`Net` includes `std::fs::Fs`, whose `close_errno` closes every descriptor, so each asks only `Fs`) |
| `Socket::connect(addr: SocketAddr, until) -> Result<Socket, ErrorKind>` (`connect_errno`) | `once` | opens a connection (the demo's clients) |
| `spawn(f: held fn())` | `tail` | starts a task (`Net` includes `std::task::Tasks`) |
| `sleep(d: Int)` | `once` | waits `d` nanoseconds (`Tasks` includes `std::time::Clock`; `accept_retrying`'s back-off) |
| `now() -> Int` | `tail` | the monotonic clock in nanoseconds (`Clock`; both executors read it with `sys_run(op_now())`) |
| `Dir`, `Reader` and `Writer`'s methods (`open_errno`, `read_at_errno`, `write_at_errno`, `sync_errno`, `size_errno`, `set_len_errno`, `mkdir_errno`, `remove_errno`, `rename_errno`, `hard_link_errno`, `list_errno`) | `once` | lesson 24's file handles (`Net` includes `std::fs::Fs`): a server reads and writes files on the executor that serves its sockets |

A socket is one of two types, each owning its descriptor: a `Listener`, which accepts, and a `Socket`, a connection, which sends and receives. Each of the first nine rows is a method of std, seven over the op named beside it and `send_all` and `recv_exact` over `send` and `recv`, looping while a count comes back short (lesson 25's server writes the loop out). The op answers the kernel's errno, an `Int`, as the device does; the method turns it into a `std::error::ErrorKind`, so a failed `send` is `Err(ConnectionReset)`, not `Err(104)`, and `e.errno()` gives the number back, `Some(104)` (`None` for the two kinds no system call answers, `WriteZero` and `UnexpectedEof`). A handler implements the `_errno` ops; a program calls the methods, naming the types in a `use` line (`use std::net::{Listener, Socket};`), and the error type, where it writes it, with `use std::error::{ErrorKind};`. A variant is written bare: in `Err(ConnectionReset)` the `Result`'s type says which enum it is.

`recv` and `send` are `once`, so a connection's reads and writes can be cancelled; `close` is `linear`, so cleanup can run it. `serve` takes its connection as a `Socket`, whose drop glue closes it through `Fs`: when a connection ends, panics or is cancelled in `recv` or `send`, the glue closes the descriptor as the connection unwinds, suspending on the same executor whose cancellation started the unwind (lesson 7's destructor, run while unwinding). The glue asks only `close` of `Fs`, and only at `linear`, so the ops it does not perform stay cancellable.

`serve` and `acceptor` are `pub`, so they declare their bounds (lesson 17), yet their rows say only `with Net`. Std declares `Net` with a default, `pub effect Net : Tasks + Fs default portable migrates cross { … }`, and a bare `Net` atom takes it: the capability is a portable token, an op may move the task to another thread (`migrates`), and a spawned task may start on another thread (`cross`). That is what both executors do, so the bound admits both, where a `pub fn`'s own default, a task that never migrates and children on the spawning thread, would admit neither. An atom that writes any of the six policy attributes (`shared`, `portable`, `any`, `migrates`, `local`, `cross`) takes exactly what it writes instead: `with Net any` admits only an executor that never moves its tasks, and neither of these does. A function that is not `pub` reads a bare atom the same way, as the declared bound its inferred one starts from.

The listener is a value the program holds, not part of the executor, so one executor serves any number of listeners. `acceptor` borrows it, and a task it spawned could not borrow it in turn: the task may run after `acceptor` returns, and nothing says the listener outlives that (R-Escape). So `main` moves the listener into the acceptor's own task, `spawn(move(l) || acceptor(&l, &left))`, and the acceptor hands each connection's task the connection itself: `move(s)` moves `s` into the task, and since a `Socket` has drop glue, the move is guarded with its destruction, so the connection is closed should the task be cancelled before it starts (lesson 8's `on_abort`, written for you).

`clients.weir` holds the demo's clients: six tasks, each sending one request (routes, a malformed request, HTTP/1.0, a `Connection` list) and reading its reply to end of stream. Both files are folded here; save them beside `main.weir` (in the playground, **Open in editor** on either program opens them as tabs).

<details><summary>http.weir (the server) and clients.weir (the demo's clients)</summary>

```weir http.weir
// The HTTP/1.1 server library the mains beside it link, unchanged: they
// differ only in the `std::net` executor they install. It performs std's
// `Net` and serves one connection per `serve`; it has no `main`.
//
// Limits: a request head must end within HEAD_MAX bytes (a longer one gets
// 400); GET /len/<n> answers n bytes of `x` for n <= BODY_MAX and 404 above
// that; any method is routed by path. A request that announces a body is
// answered and its connection closed, the body not run as a request. A request
// with no Host is answered, which HTTP/1.1 has a server refuse: no route here
// depends on one. There is no limit on the time a head takes, so a client that
// sends half of one holds its connection: `examples/deadlines.weir` is a server
// that sets one, at the price of a clock read and a timer a request.

use std::net::{Listener, Net, Shutdown, Socket};
use std::scan;
use std::time::{Duration, Instant};

pub const HEAD_MAX: usize = 1024;
pub const BODY_MAX: usize = 4096;

// A reply: its status line and headers, then a body of at most BODY_MAX bytes.
pub const REPLY_MAX: usize = BODY_MAX + 256;

// How long, and for how many bytes, a client that is still sending is heard
// out once its last reply is sent.
const PATIENCE: Duration = Duration::SECOND;
pub const UNHEARD_MAX: usize = 262144;

// What a well-formed request asks for.
enum Route: copy {
    Hello,
    Len(usize),
    NotFound,
}

// What happens to the connection after the reply: it stays open (HTTP/1.1's
// default, no header), stays open and says so (HTTP/1.0 that asked), or closes.
enum Conn: copy {
    Persist,
    KeepAlive,
    Close,
}

struct Request: copy {
    route: Route,
    conn: Conn,
    // Asked with HEAD, whose reply has the same head and no body.
    head_only: Bool,
    // A body follows the head.
    body: Bool,
}

// The byte helpers below need no `Panic`: each index is proved in bounds by a
// dominating comparison with b.len(), so an argument out of range answers
// false, hi or nl instead of trapping; each passes its range to std::bytes or
// std::scan, whose `find` tests 64 bytes a step.

// Whether b[at..end) begins with s.
fn starts_at(b: &[u8], at: usize, end: usize, s: Str) -> Bool {
    at <= end <= b.len() && b[at..end].starts_with(s.as_bytes())
}

// Whether b[lo..hi) is the lowercase text s, ignoring ASCII case: header names are
// case-insensitive (RFC 9110 §5.1).
fn eq_nocase(b: &[u8], lo: usize, hi: usize, s: Str) -> Bool {
    lo <= hi <= b.len() && b[lo..hi].eq_ignore_ascii_case(s.as_bytes())
}

// Where the first head in b[0..n) begins, and where it ends (after CRLF CRLF), 0
// while it is incomplete. One empty line before it is passed over: some clients
// send one after a body (RFC 9112 §2.2).
fn head(b: &[u8], n: usize) -> (usize, usize) {
    let v = if n <= b.len() { &b[..n] } else { b };
    let rest = v.strip_prefix(b"\r\n") ?? v;
    let at = v.len() -% rest.len();
    match rest.find(b"\r\n\r\n") {
        Some(i) => (at, at +% i +% 4),
        None => (at, 0),
    }
}

// The index of the first byte equal to c in b[lo..hi), or hi.
fn find(b: &[u8], lo: usize, hi: usize, c: u8) -> usize {
    let e = if hi > b.len() { b.len() } else { hi };
    let i = scan::find(&b[..e], lo, c);
    if i < e { i } else { hi }
}

// The end of the line b[at..nl) without its trailing '\r'.
fn line_end(b: &[u8], at: usize, nl: usize) -> usize {
    if at < nl <= b.len() && b[nl - 1] == b'\r' { nl - 1 } else { nl }
}

// The first index of b[lo..hi) past spaces and tabs, or hi.
fn skip_ows(b: &[u8], lo: usize, hi: usize) -> usize {
    let e = hi;
    if e > b.len() { e = b.len() };
    let i = lo;
    while i < e && (b[i] == b' ' || b[i] == b'\t') { i += 1 };
    if i < e { i } else { hi }
}

// The end of b[lo..hi) without its trailing spaces and tabs.
fn trim_ows(b: &[u8], lo: usize, hi: usize) -> usize {
    let i = hi;
    if i > b.len() { i = b.len() };
    while i > lo && (b[i - 1] == b' ' || b[i - 1] == b'\t') { i -= 1 };
    i
}

// The connection's fate from the header lines in b[lo..hi), the last of them
// empty, and whether a body follows; None when a line is no `NAME: VALUE`. Each
// `Connection` field is a comma-separated list of options (RFC 9110 §7.6.1);
// HTTP/1.0 closes unless it lists keep-alive, HTTP/1.1 stays open unless it
// lists close or the request has a body.
//
// What two servers would read differently is refused, not passed over, since
// what one of them takes for a body the next would run (RFC 9112 §11.2): a name
// with a byte that is no token's, as the space of `Content-Length : 5` (§5.1) or
// the one that folds a line into the one before (§5.2), and two Hosts (§3.2).
//
// So are a 0, and a `\r` that ends no line, which some take for a line's end (RFC
// 9112 §2.2, RFC 9110 §5.5): `crs`, how many stand in b[lo..hi), is how many lines
// end in one.
fn fields(b: &[u8], lo: usize, hi: usize, http10: Bool, crs: usize) -> Option<(Conn, Bool)> with
    Panic,
{
    let close = false;
    let keep_alive = false;
    let body = false;
    let host = false;
    let at = lo;
    loop {
        let nl = find(b, at, hi, b'\n');
        let e = line_end(b, at, nl);
        crs -%= nl - e;
        if at == e {
            // An empty line before the last ends the head for some.
            if nl + 1 < hi || crs != 0 { return None };
            break
        };
        let colon = find(b, at, e, b':');
        if colon == e || !is_token(&b[at..colon]) { return None };
        // The length tells the names apart but for one comparison.
        match colon - at {
            4 => if eq_nocase(b, at, colon, "host") {
                if host { return None };
                host = true
            },
            10 => if eq_nocase(b, at, colon, "connection") {
                let i = colon + 1;
                while i <= e {
                    let comma = find(b, i, e, b',');
                    let s = skip_ows(b, i, comma);
                    let t = trim_ows(b, s, comma);
                    close |= eq_nocase(b, s, t, "close");
                    keep_alive |= eq_nocase(b, s, t, "keep-alive");
                    i = comma + 1
                }
            },
            14 => if eq_nocase(b, at, colon, "content-length") {
                let s = skip_ows(b, colon + 1, e);
                let t = trim_ows(b, s, e);
                if s == t { return None };
                for &c in &b[s..t] {
                    if !(c in b'0'..=b'9') { return None };
                    body |= c != b'0'
                }
            },
            17 => body |= eq_nocase(b, at, colon, "transfer-encoding"),
            _ => (),
        };
        at = nl + 1
    };
    let conn = if close || body || http10 && !keep_alive {
        Close
    } else if http10 {
        KeepAlive
    } else {
        Persist
    };
    Some((conn, body))
}

// The characters of a token (RFC 9110 §5.6.2), as a method and a field's name are.
const TOKEN: [Bool; 256] = token_table();

const fn token_table() -> [Bool; 256] {
    let t = [false; 256];
    for i in 0usize..256 {
        t[i] = match i.wrap::<u8>() {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' => true,
            b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' => true,
            b'-' | b'.' | b'^' | b'_' | b'`' | b'|' | b'~' => true,
            _ => false,
        }
    };
    t
}

fn is_token(b: &[u8]) -> Bool {
    for &c in b { if !TOKEN[usize::from(c)] { return false } };
    b.len() > 0
}

// The value of the decimal text b[lo..hi): one to five digits, at most BODY_MAX.
fn decimal(b: &[u8], lo: usize, hi: usize) -> Option<usize> with Panic {
    if lo >= hi || hi - lo > 5 {
        None
    } else {
        let v = 0;
        let i = lo;
        let ok = true;
        while ok && i < hi {
            let c = b[i];
            if c in b'0'..=b'9' { v = v * 10 + (c - b'0').wrap::<usize>() } else { ok = false };
            i += 1
        };
        if ok && v <= BODY_MAX { Some(v) } else { None }
    }
}

// Where the path of the target b[lo..hi) begins, None when the target is neither a
// path nor `http://HOST` and one, the form a proxy is sent and every server
// takes (RFC 9112 §3.2.2).
fn path(b: &[u8], lo: usize, hi: usize) -> Option<usize> with Panic {
    for &c in &b[lo..hi] { if !(b'!' <= c <= b'~') { return None } };
    if lo < hi && b[lo] == b'/' { return Some(lo) };
    let host = lo + 7;
    if host >= hi || !eq_nocase(b, lo, host, "http://") { return None };
    let at = find(b, host, find(b, host, hi, b'?'), b'/');
    if at == host { None } else { Some(at) }
}

// The route for the path b[lo..hi); one that is empty is `/`.
fn route(b: &[u8], lo: usize, hi: usize) -> Route with Panic {
    if lo == hi || hi - lo == 1 && b[lo] == b'/' {
        Hello
    } else if starts_at(b, lo, hi, "/len/") {
        decimal(b, lo + 5, hi).map(|n| Len(n)) ?? NotFound
    } else {
        NotFound
    }
}

// The request whose head is b[0..end) (through its blank line), or None when
// its request line is not `METHOD SP TARGET SP VERSION` with VERSION `HTTP/1.`
// and a digit, or a header line is malformed.
fn parse(b: &[u8], end: usize) -> Option<Request> with Panic {
    let nl = find(b, 0, end, b'\n');
    let e = line_end(b, 0, nl);
    let s1 = find(b, 0, e, b' ');
    let s2 = if s1 < e { find(b, s1 + 1, e, b' ') } else { e };
    if e - s2 != 9 || !starts_at(b, s2 + 1, e, "HTTP/1.") || !(b[e - 1] in b'0'..=b'9') {
        return None
    };
    if !is_token(&b[..s1]) || find(b, 0, end, 0) < end { return None };
    let lo = path(b, s1 + 1, s2)?;
    // `path` has refused a `\r` before `e`.
    let crs = scan::count(&b[..end], nl, b'\r');
    let (conn, body) = fields(b, nl + 1, end, b[e - 1] == b'0', crs)?;
    let head_only = s1 == 4 && starts_at(b, 0, s1, "HEAD");
    Some(Request { route: route(b, lo, s2), conn, head_only, body })
}

// Whether the connection ends after the reply to req.
fn closes(req: Option<Request>) -> Bool {
    let Some(q) = req else { return true };
    q.conn is Close
}

// Whether a body follows the head of req.
fn has_body(req: Option<Request>) -> Bool {
    let Some(q) = req else { return false };
    q.body
}

// Writes the status line and headers for a reply with a body of len bytes;
// returns the index after the blank line.
fn put_head(out: &mut [u8], status: Str, len: usize, conn: Conn) -> usize with Panic {
    let at = out.put_str(0, "HTTP/1.1 ");
    at = out.put_str(at, status);
    at = out.put_str(at, "\r\nContent-Length: ");
    at += out[at..].fmt_uint(len.wrap::<u64>()).unwrap();
    at = out.put_str(at, "\r\n");
    at = match conn {
        Persist => at,
        KeepAlive => out.put_str(at, "Connection: keep-alive\r\n"),
        Close => out.put_str(at, "Connection: close\r\n"),
    };
    out.put_str(at, "\r\n")
}

// Writes the reply to req (None: a malformed or over-long request) into out;
// returns its length.
fn respond(req: Option<Request>, out: &mut [u8]) -> usize with Panic {
    match req {
        None => {
            let at = put_head(out, "400 Bad Request", 12, Close);
            out.put_str(at, "bad request\n")
        },
        Some(q) => match q.route {
            Hello => {
                let at = put_head(out, "200 OK", 12, q.conn);
                if q.head_only { at } else { out.put_str(at, "hello, weir\n") }
            },
            Len(n) => {
                let at = put_head(out, "200 OK", n, q.conn);
                if q.head_only { return at };
                let i = 0;
                while i < n {
                    out.set(at + i, b'x');
                    i += 1
                };
                at + n
            },
            NotFound => {
                let at = put_head(out, "404 Not Found", 10, q.conn);
                if q.head_only { at } else { out.put_str(at, "not found\n") }
            },
        },
    }
}

// Ends a connection whose client is still sending, once its reply is sent: closed
// with bytes unread, or still coming, it would be reset, and the client lose the
// reply before it read it (RFC 9112 §9.6). Reads to the client's end of the
// stream, for PATIENCE or for UNHEARD_MAX bytes. The clock is asked, since a
// `recv` past its instant still takes what is there, and a flood always is.
fn hear_out(s: &Socket, scratch: &mut [u8]) with Net {
    if s.shutdown(Shutdown::Write).is_err() { return };
    let until = Instant::after(PATIENCE);
    let heard = 0usize;
    while heard < UNHEARD_MAX && until.left().is_some() {
        match s.recv(scratch, Some(until)) {
            Ok(n) if n > 0 => heard +|= n,
            _ => return,
        }
    }
}

// Serves requests on s until the client closes, a read or write fails, or a
// reply closes the connection. Bytes after a request's header block are kept
// for the next request. `Socket` is std's: its drop glue closes the fd through
// the executor's own Fs, so a connection that ends, panics or is cancelled in
// recv or send closes it as it unwinds.
pub fn serve(s: Socket) with Net, Panic {panic: raise} portable {
    let buf = [0u8; HEAD_MAX];
    let out = [0u8; REPLY_MAX];
    let have = 0;
    let open = true;
    while open {
        let (at, end) = head(&buf, have);
        let eof = false;
        while end == 0 && have < HEAD_MAX && !eof {
            match s.recv(&mut buf[have..], None) {
                Ok(n) => if n == 0 { eof = true } else { have += n },
                Err(_) => eof = true,
            };
            (at, end) = head(&buf, have)
        };
        if eof {
            open = false
        } else {
            let req = if end == 0 { None } else { parse(&buf[at..], end - at) };
            let total = respond(req, &mut out);
            let ok = s.send_all(&out[..total], None).is_ok();
            let j = 0;
            while end + j < have {
                buf.set(j, buf[end + j]);
                j += 1
            };
            have -= end;
            if !ok || closes(req) {
                open = false;
                // More came than the head, or was announced. A client that sent no more is not
                // waited for: under `Blocking` each wait holds a thread.
                if ok && (have > 0 || has_body(req)) { hear_out(&s, &mut out) }
            }
        }
    }
}

// One connection's fault isolation: a panic performed while serving it (an
// index out of bounds) unwinds that connection only, and its Socket's drop glue closes the fd.
handler ConnPanic: shared for Panic {
    raise fn panic(m) {
        event(m)
    }
}

// The acceptor: while an admission is left in `left`, accepts a connection on
// l and moves it into a task of its own, which serves it under ConnPanic (if
// that task is cancelled before it starts, its `Socket` closes as the `move`
// entry is destroyed). The caller moves the listener into the acceptor's own
// task: a task the acceptor spawned could not borrow `l` itself.
pub fn acceptor(l: &Listener, left: &Atomic<Int>) with Net {
    while left.fetch_sub(1, AcqRel) > 0 {
        let Ok(s) = l.accept_retrying(None) else { return };
        spawn(move(s) || { with ConnPanic { serve(s) } })
    }
}
```

```weir clients.weir
// The closed-world clients a self-testing main runs, one admission each: each
// opens one connection, sends one request, reads the reply to end of stream
// and prints its label when the reply has the text it wants. So every request
// here must make the server close, or its client never finishes.

use std::bytes::{contains};
use std::ip::{SocketAddr};
use std::net::{Net, Socket};
use http::REPLY_MAX;

// One request on a new connection: sends req, reads the reply to end of
// stream into reply, and returns whether the reply contains want (false when
// the connection fails). The Socket's drop glue closes the connection.
fn fetch(port: u16, req: &[u8], reply: &mut [u8], want: Str) -> Bool with Net, Panic portable {
    let Ok(s) = Socket::connect(SocketAddr::loopback(port), None) else { return false };
    if s.send_all(req, None).is_err() { return false };
    let got = 0;
    while got < reply.len() {
        match s.recv(&mut reply[got..], None) {
            Ok(k) if k > 0 => got += k,
            _ => break,
        }
    };
    contains(&reply[..got], want.as_bytes())
}

// A client task's own Panic handler: the task is spawned, so it may outlive any
// handler its spawner could pass it.
handler ClientPanic: shared for Panic {
    raise fn panic(m) {
        event(m)
    }
}

// Sends the request text and prints label when the reply contains want.
fn check(port: u16, text: Str, want: Str, label: Str) with Net {
    with ClientPanic;
    let reply = [0u8; REPLY_MAX];
    if fetch(port, text.as_bytes(), &mut reply, want) { event(label) } else { event("FAILED") }
}

// The connections spawn_clients makes: the admissions the closed world needs.
pub fn admissions() -> Int {
    6
}

// Spawns one task per client.
pub fn spawn_clients(port: u16) with Net {
    spawn(|| {
        check(port, "GET / HTTP/1.1\r\nConnection: close\r\n\r\n", "hello, weir\n", "GET / ok")
    });
    spawn(|| {
        check(
            port,
            "GET /len/16 HTTP/1.1\r\nConnection: close\r\n\r\n",
            "xxxxxxxxxxxxxxxx",
            "GET /len/16 ok",
        )
    });
    spawn(|| {
        check(
            port,
            "GET /nope HTTP/1.1\r\nConnection: close\r\n\r\n",
            "404 Not Found",
            "GET /nope ok",
        )
    });
    spawn(|| check(port, "GARBAGE\r\n\r\n", "400 Bad Request", "malformed: 400"));
    spawn(|| check(port, "GET / HTTP/1.0\r\n\r\n", "Connection: close", "HTTP/1.0: closed"));
    spawn(|| {
        check(
            port,
            "GET / HTTP/1.1\r\nConnection: TE, close\r\n\r\n",
            "Connection: close",
            "Connection list: closed",
        )
    })
}
```

</details>

### Blocking

`std::net::Blocking` answers each `Net` op with one blocking system call: its clause for `recv_errno` is `tail fn recv_errno(fd: &Fd, b: &mut [u8]) { match sys_run_in(self.s, op_recv(fd, b, NO_DEADLINE)) { Some(r) => r, None => Err(125) } }`, a call that waits as an entry of the executor's table `self.s`, so `stop()` can end the wait (`None`, answered as `ECANCELED`, which `recv` hands its caller as `Err(Cancelled)`). `spawn` queues the task, and a pool of 256 OS threads in its `finally` runs each queued task to its end, so a keep-alive connection holds its thread until the client closes it. The main puts the admissions in an `Atomic<Int>` the acceptor counts down and installs the executor; inside it, it opens the listener and moves it into the acceptor's task, which closes it as it ends:

```weir
// `http.weir`'s server and six clients in one process, on the blocking runtime: the server is
// admitted one connection per client (`admissions()`), answers each and stops. Each client
// prints its label once its reply holds the text it wants, so the trace is the test.
//
//   weir run examples/http/blocking_selftest.weir
//   weir explore --max-paths 200 examples/http/blocking_selftest.weir  200 other schedules
use std::ip::{SocketAddr};
use std::net::{Blocking, Listener};
use http::acceptor;
use clients::{admissions, spawn_clients};

const PORT: u16 = 18080;

fn main() -> Int with Alloc, Panic, Reactor, Sys, Threads {
    let left = atomic(admissions());
    with Blocking(slots(), 256, atomic(false)) {
        match Listener::bind(SocketAddr::loopback(PORT), 128) {
            Ok(l) => {
                spawn(move(l) || acceptor(&l, &left));
                spawn_clients(PORT);
                0
            },
            Err(_) => 1,
        }
    }
}

//> outcome: value 0
//> trace: GET / ok, GET /len/16 ok, GET /nope ok, malformed: 400, HTTP/1.0: closed, Connection list: closed
```
```text
outcome: value 0
trace: GET / ok, GET /len/16 ok, GET /nope ok, malformed: 400, HTTP/1.0: closed, Connection list: closed
```

### Evented

`std::net::Evented` answers the same ops by submitting them to the reactor with `slot_submit`: the clause takes the caller's continuation as `cont k`, parks it in a slot, and returns to the worker, or cancels `k` once `stop()` has run (`once fn recv_errno(fd: &Fd, b: &mut [u8]) cont k { if self.stopped.load(SeqCst) { cancel k } else { let w = slot_new(self.s); slot_submit(self.s, w, k, op_recv(fd, b, NO_DEADLINE)) } }`). `workers` threads (the handler's second field, `Evented(slots(), workers, atomic(false))`) run the ready tasks in `finally` and reap completions; a completion makes its task ready again. `send_errno` first tries the write with `sys_try`, which never waits: a reply the socket takes at once answers `Some`, and the clause resumes `k` with it at once, so the task runs on without parking. Only `None`, a full send buffer, submits the write. `recv_errno` does not try first, since a keep-alive client's next request is rarely there yet. The main differs only in its import and its executor, given two workers:

```weir
// `http.weir`'s server and six clients in one process, on the evented runtime: the server is
// admitted one connection per client (`admissions()`), answers each and stops. Each client
// prints its label once its reply holds the text it wants, so the trace is the test.
//
//   weir run examples/http/evented_selftest.weir
//   weir explore --max-paths 200 examples/http/evented_selftest.weir   200 other schedules
use std::ip::{SocketAddr};
use std::net::{Evented, Listener};
use http::acceptor;
use clients::{admissions, spawn_clients};

const PORT: u16 = 18080;

fn main() -> Int with Alloc, Panic, Reactor, Sys, Threads {
    let left = atomic(admissions());
    with Evented(slots(), 2, atomic(false)) {
        match Listener::bind(SocketAddr::loopback(PORT), 128) {
            Ok(l) => {
                spawn(move(l) || acceptor(&l, &left));
                spawn_clients(PORT);
                0
            },
            Err(_) => 1,
        }
    }
}

//> outcome: value 0
//> trace: GET / ok, GET /len/16 ok, GET /nope ok, malformed: 400, HTTP/1.0: closed, Connection list: closed
```
```text
outcome: value 0
trace: GET / ok, GET /len/16 ok, GET /nope ok, malformed: 400, HTTP/1.0: closed, Connection list: closed
```

### Side by side

Both handlers are ordinary Weir in `std/net.weir`, written without `unsafe`: the device, the reactor and the threads come from the root capabilities `main` supplies (`Sys`, `Reactor`, `Threads`).

| | `Blocking` | `Evented` |
|---|---|---|
| a connection holds | an OS thread, one of at most `threads` | a task frame |
| `listen_errno`, `accept_errno`, `connect_errno` | `tail`: `sys_run_in(self.s, op_accept(l, NO_DEADLINE))` (`listen_errno`: `sys_run`) | `once`, `cont k`: `cancel k` once `self.stopped`, else `let w = slot_new(self.s); slot_submit(self.s, w, k, op_accept(l, NO_DEADLINE))` |
| `sleep` | `once`, `cont k`: `slot_submit(self.s, w, k, op_timeout(d))`, the task parks and its thread runs another | the same |
| `recv_errno`, `close_errno` | `tail`: `sys_run_in(self.s, op_recv(fd, b, NO_DEADLINE))` (`close_errno`: `sys_run`) | `once` (`close_errno`: `linear`, without the `stopped` test), `cont k`: `cancel k` once `self.stopped`, else `let w = slot_new(self.s); slot_submit(self.s, w, k, op_recv(fd, b, NO_DEADLINE))` |
| `send_errno` | `tail`: `sys_run_in(self.s, op_send(fd, b, NO_DEADLINE))` | `once`, `cont k`: `sys_try(op_send(fd, b, NO_DEADLINE))`, then `resume k(r)` on `Some(r)` or `slot_submit` on `None` |
| `spawn` | the same | the same |
| `finally` | `par[th] i in 0..256`: run queued tasks to their end | `par[th] i in 0..self.workers`: run ready tasks, `slot_reap` completions |
| `stop()` | each call waiting in the table, and each made from then on, answers `Err(125)` (`ECANCELED`; `Err(Cancelled)` from std's functions) | the task is cancelled at its next suspension; ops in flight are asked to cancel |
| `main`'s row | `Alloc, Reactor, Sys, Threads` | the same |

A handler may implement an op at a stricter kind (lesson 6), and a `once` or `linear` op may be answered at `tail`: the clause returns the op's result, so the caller never suspends. Under `Blocking` no op of `serve` suspends, and `serve` is a plain function; under `Evented` each one may, and `serve` becomes a state machine. The two traces agree here, but nothing in the program orders the connections, so another schedule may interleave them differently.

Compare the lowered code with `weir build -O --emit-llvm`. In the blocking self-test's build `serve` is an ordinary function, `define internal { ptr, i8 } @w.fn_serve__http.18(ptr %arg.0, ptr %arg.1, %s.Socket__std__net %arg.2)`. In the evented one the same function is a step function over a frame, `define internal { i8, { ptr, i8 } } @w.fn_serve__http.15(ptr %frame, i8 %cancel)`, which the reactor calls again each time one of its operations completes.

`examples/http/blocking.weir` and `examples/http/evented.weir` are the same server without the clients, serving forever: `weir build -O examples/http/evented.weir -o server && ./server` listens on port 8080 (or the port its first argument names), and `curl -s localhost:8080/len/16` reads the same routes from both builds. The native tests build them so, on a free port.

## 21. The standard library

`std` is the standard library, built into `weir`: `use std::map::{HashMap};` loads it from any file, in a package or not, and never a `std` directory of your own (lesson 18). It is ordinary Weir code over the prelude's `Buf`: `std::cmp` has the traits `Eq`, `Ord` and `Hash`, their impls for the built-in types and named derives; `std::buf` has methods on `Buf`, and `std::cell` on the prelude's `OnceCell` (a cell set once, `c.set(v)`, then read from any thread, `c.get()`); `std::map` has `HashMap`, `std::set` has `HashSet`, `std::deque` has `Deque` and `std::heap` has `BinaryHeap`; `std::time`, `std::rand` and `std::task` declare the effects `Clock`, `Random` and `Tasks`, and `std::sim` handles them deterministically (`world(start, Draws::Seed(seed), || …)` runs a closure and the tasks it spawns in virtual time, with a seeded generator, and `net_world(start, Draws::Seed(seed), net, || …)` does the same over a simulated network); `std::task::Pool` runs tasks on worker threads that steal from each other (`with Pool(slots(), workers, atomic(false)) { … }`, where setting `stop` cancels each task at its next suspension) and `std::task::Join` carries a task's result back to the task that joins it (`spawn(|| a.set(v))`, then `a.join()`); `std::net` declares `Net` and its two real executors, `Evented` and `Blocking` (lesson 20). A map's key type needs `Eq` and `Hash`, and a struct gets both by naming the derives, which compare and hash it field by field (lesson 16's named impls).

Every module, item, method and op of std is documented in its reference, which `weir doc --std --out std-ref` writes (open `std-ref/index.html`, or read the Markdown pages) (the playground serves it under `std/`): each declaration as std writes it, with its row and an op's control kind, what it is for, and a function's committed interface.

```weir
use std::cmp::{Eq, Hash, DeriveEq, DeriveHash};
use std::map::{HashMap};

struct Pos: copy {
    x: Int,
    y: Int,
}

impl Eq for Pos = DeriveEq;

impl Hash for Pos = DeriveHash;

fn main() -> Int with Alloc, Panic {
    let visits: HashMap<Pos, Int> = HashMap::new();
    for step in 0..12 {
        let p = Pos { x: step % 3, y: step % 2 };
        match visits.get_mut(&p) {
            Some(n) => *n = *n + 1,
            None => {
                visits.insert(p, 1);
                event("new");
            },
        }
    };
    let corner = visits.get(&Pos { x: 0, y: 0 }).copied() ?? 0;
    visits.len().wrap::<Int>() * 10 + corner
}
```

```text
outcome: value 62
trace: new, new, new, new, new, new
```

Twelve steps visit six positions, `(0, 0)` twice. `insert` grows the table, so its row has `Alloc`; `get`, `get_mut` and `remove` allocate nothing, and no method of the map panics: an index the checker cannot prove in bounds is tested, and the miss answers `None`. `get` answers a borrow, an `Option<&Int>`, and `copied()` makes it an `Option<Int>` (`cloned()` for a value that owns memory).

Try it: delete `impl Hash for Pos = DeriveHash;`. Each map call needs a `Hash` for `Pos`, and none is in scope: ``error[S-Cap]: no `Hash<Pos>` capability in scope, which `HashMap::new` needs`` (at `main.weir:13:37`), with ``3 other uses in `main` need `Hash<Pos>` too`` under it and its notes at `get_mut`, `insert` and `get`.

A map is iterated two ways. `for (k, v) in &m`, as in Rust, pulls `m.iter()`, which yields each entry as a `(&key, &value)` pair of borrows, for any key and value, and the `for` pattern takes the pair apart (`m.keys()` and `m.values()` yield one borrow each, `.copied()` turns them into copies). `m.for_each(|k, v| …)` lends each key and value to a closure instead (`for_each_mut` lends the value `&mut`). Both visit the entries in insertion order until a `remove`:

```weir
use std::map::{HashMap};

fn main() -> Int with Alloc, Panic {
    let stock: HashMap<Str, Int> = HashMap::new();
    stock.insert("bolts", 40);
    stock.insert("nuts", 25);
    stock.insert("gears", 7);
    let total = 0;
    for (name, n) in &stock {
        if *n < 10 { event(*name) }
        total += *n
    };
    let low = 0;
    stock.for_each(|_, n| { if *n < 30 { low = low +% 1 } });
    total * 10 + low
}
```

```text
outcome: value 722
trace: gears
```

The checker reads std as its committed interfaces, the `.iface` files of lesson 18, not its bodies, so a program pays for std's declarations only; `weir run` and `weir build` load the bodies of the modules a program uses. `std::buf` adds methods to `Buf`, which exist where the module is loaded: `use std::buf::{};` names nothing and loads it.

```weir
use std::buf::{Buf};

fn main() -> Int with Alloc, Panic {
    let v: Buf<Int> = Buf::new();
    for i in 0..8 {
        v.push(i * 5 % 8);
    };
    v.sort();
    v.retain(|x: &Int| *x % 2 == 1);
    let at = match v.binary_search(5) {
        Ok(i) => i.wrap::<Int>(),
        Err(_) => -1,
    };
    at * 10 + v.len().wrap::<Int>()
}
```

```text
outcome: value 24
trace:
```

`sort` uses the `Ord` impl `std::cmp` gives `Int`; `retain` keeps the odd values `1, 3, 5, 7` and destroys the others with `Free`; `binary_search` finds `5` at index 2. `Buf` declares no `sort` of its own: a method a `Buf`, an array or a slice lacks is `std::slice`'s function of that name over its view, so `v.sort()` is `std::slice::sort(&mut v[..])`, and `sort_unstable`, `chunks` and `windows` are reached the same way. The prelude's own `Buf` methods (`push`, `pop`, `swap`, `insert`, `remove`, `truncate`, …) need no `use`. Lesson 16's hand-written sort teaches how a generic algorithm is checked; std's is the one to call.

Binary data goes through `std::wire`: `put_u16_be(&mut out, v)`, `put_u64_le`, their signed and float twins, LEB128 `put_varint` and a length-prefixed `put_bytes` append to a `Buf<u8>`, and a `Cursor` over a `&[u8]` reads them back in order, moving past each. A read that finds too few bytes is a value: `None` for a fixed width, `Err(Short)` for a varint or a string (beside `Overlong` and `Overflow` for bytes no encoder writes), and the cursor stays where it was, so a parser of a stream reads again once more bytes have come. No read panics, so a parser needs no length test before each field, and `get_bytes` answers a view of the input, no copy.

```weir
use std::buf::{Buf};
use std::wire::{Cursor, Short, put_u16_be, put_u64_le, put_bytes};

fn main() -> Int with Alloc {
    let out: Buf<u8> = Buf::new();
    put_u16_be(&mut out, 7);
    put_u64_le(&mut out, 1000);
    put_bytes(&mut out, b"key");
    let c = Cursor::new(&out[..]);
    let Some(kind) = c.get_u16_be() else { return -1 };
    let Some(n) = c.get_u64_le() else { return -2 };
    let Ok(key) = c.get_bytes() else { return -3 };
    // The first 12 of the 14 bytes: the string's length came, two of its bytes did not.
    let Some(early) = Cursor::new(&out[..]).take(12) else { return -4 };
    let r = Cursor::new(early);
    let _ = r.get_u16_be();
    let _ = r.get_u64_le();
    if r.get_bytes() == Err(Short) { event("short") };
    if r.get_u64_le().is_none() { event("no u64") };
    Int::from(kind) *% 10000 +% n.wrap::<Int>() +% key.len().wrap::<Int>()
}
```

```text
outcome: value 71003
trace: short, no u64
```

`Clock` and `Random` are effects like any other, and the root supplies neither, so code reads the time or draws a number only through a handler its caller installs. `world(start, Draws::Seed(seed), body)` from `std::sim` installs both: a clock at `start` and a generator seeded with `seed`. A retry schedule with random jitter is then the same on every run:

```weir
use std::time::{Clock};
use std::rand::{Random};
use std::sim::{world, Draws};

// When retry `n` runs: `n` hundred ticks from now, plus up to 9 ticks of jitter.
fn retry_at(n: Int) -> Int with Clock, Random {
    let jitter = Random.next() % 10;
    Clock.now() +% n *% 100 +% jitter
}

fn schedule() -> Int with Clock, Random {
    let first = retry_at(1);
    let second = retry_at(2);
    event("scheduled");
    first *% 10000 +% second
}

fn main() -> Int with Alloc, Panic {
    let a = world(5000, Draws::Seed(42), || schedule());
    let b = world(5000, Draws::Seed(42), || schedule());
    let c = world(5000, Draws::Seed(43), || schedule());
    if a == b && a != c { a } else { 0 }
}
```

```text
outcome: value 51065205
trace: scheduled, scheduled, scheduled
```

Seed 42 draws jitter 6, then 5: retries at ticks 5106 and 5205, both times. Seed 43 draws other numbers. `main`'s row names neither effect, because each `world` call supplies them to its closure; it names `Alloc` and `Panic`, which `world` needs for the executor below. With no `Panic` in the row, `%` must be proved by facts (lesson 1); a positive literal divisor is that proof, whatever `Random.next()` draws.

Try it: replace `world(5000, Draws::Seed(42), || schedule())` with `schedule()`. Nothing in `main` supplies a clock: ``error[S-Cap]: no `Clock` capability in scope, which `schedule` needs`` (at `main.weir:19:13`), then the same for `Random`.

`world` is also an executor: `Clock.sleep(d)` parks the task that calls it, and `spawn` from `std::task` starts another. `Tasks` includes `Clock` (`effect Tasks : Clock`), so code written `with Clock` runs in a task unchanged, under `world` and under `Pool`, whose tasks may wake on another thread: `Clock`'s default is `migrates`, so a `pub fn` written `with Clock` admits both. Under `world` every task runs on one thread in virtual time, which moves only while every task sleeps, and by 61 microseconds each time 61 tasks yielded, so a task may yield until another wakes:

```weir
use std::time::{Clock};
use std::sim::{world, Draws};

fn nap(name: Str, d: Int) with Clock {
    Clock.sleep(d);
    event(name)
}

fn main() -> Int with Alloc, Panic {
    world(0, Draws::Seed(1), || {
        spawn(|| nap("slow", 30));
        spawn(|| nap("fast", 10));
        Clock.sleep(20);
        event("body");
        Clock.now()
    })
}
```

```text
outcome: value 20
trace: fast, body, slow
```

The body sleeps first, so the tasks start; they wake in deadline order, and the run takes no real time. `world` returns once every task has finished, the body's value. When several tasks are due at one tick, the seed draws which runs first, so a seed is a schedule: `weir explore` finds one path. A task runs after the body that spawned it may have returned, so it captures only copies and the `Tasks` capability; it reports what it did with `event`, or is handed what it needs by value.

A tick of `Clock` is a nanosecond, under every handler: the executors read the device's monotonic clock, and a simulated clock counts the nanoseconds its sleepers ask for. `std::time` types them, so a millisecond cannot be added to a nanosecond by mistake: a `Duration` is a signed span (`Duration::from_millis(20)`, written `20ms`), an `Instant` a point of the clock, and `sleep` and `sleep_until` wait on them. The nap above, typed:

```weir
use std::sim::{world, Draws};
use std::string::{println};
use std::time::{Clock, Duration, Instant, sleep};

fn nap(name: Str, d: Duration) with Clock {
    sleep(d);
    event(name)
}

fn main() with Alloc, Stdout, Panic {
    let took = world(0, Draws::Seed(1), || {
        let start = Instant::now();
        spawn(|| nap("slow", Duration::from_millis(30)));
        spawn(|| nap("fast", Duration::from_millis(10)));
        sleep(Duration::from_millis(20));
        event("body");
        start.elapsed()
    });
    println(f"the body took {took}, {took.as_nanos()} ns");
}
```

```text
the body took 20ms, 20000000 ns
outcome: value ()
trace: fast, body, slow
```

`start.elapsed()` is the clock's reading less `start`, as a `Duration`; a span between two instants is signed, so one taken the wrong way round is negative rather than a panic. The date is another clock: `std::calendar::Timestamp::now()` needs `WallClock` in the row, which `with SystemClock { … }` serves from the host and `std::sim::SimWallClock(start)` from a date a test sets, and a `Timestamp` reads and writes RFC 3339 (`Timestamp::parse_rfc3339(b"2026-11-26T19:20:41Z")`) and HTTP dates, its `to_date_time()` giving the `Date` and `Time` in UTC. A wait can take a deadline too: `ch.recv_timeout(Duration::from_millis(50))` answers `Err(Timeout)` when nothing came in time.

### Tests

A `#[test]` function is a root like `main` that `weir test` runs as a program of its own; it passes when it returns. `std::test` has the checks: `assert(c, m)` panics with `m` unless `c`; `assert_eq(a, b)` and `assert_ne(a, b)` compare through `Eq` and, failing, panic with both values shown by `std::debug::Debug`, as Rust's `{:?}` writes them (`"a b"` with its quotes, `b"a\n"` with its escapes); `assert_some`, `assert_ok` and `assert_err` answer the payload they check for; `expect_panic(f)` runs `f`, which must panic, and answers its message, so a panic path is tested like any other:

```weir
use std::test::{assert, assert_eq, expect_panic};

// The slot's value, taken out: the slot is empty after.
fn take_one(slot: &mut Option<Int>) -> Int with Panic {
    slot.take().expect("the slot is empty")
}

#[test]
fn takes_once() with Free, Panic {
    let slot = Some(7);
    assert_eq(take_one(&mut slot), 7);
    assert(slot.is_none(), "a take leaves `None`");
    let m = expect_panic(|| -> Int with Panic { take_one(&mut slot) });
    assert_eq(m, "the slot is empty");
}

fn main() -> Int with Free, Panic {
    takes_once();
    let slot: Option<Int> = None;
    assert_eq((slot ?? 1) + 1, 3);
    0
}
```

```text
outcome: halt "assert_eq failed: left 2, right 3" at 20:5
trace: fatal:assert_eq failed: left 2, right 3
```

`weir test main.weir` prints `test takes_once: ok`; `main` calls the test too, then checks a sum it got wrong. The halt names the check and both values: `assert_eq` formats them into a buffer on the stack and panics through `panic_detail("assert_eq failed", …)`, whose `Panic` handler sees only `assert_eq failed` while the root's halt appends the detail, as a failed bounds check's names the index and the length. `assert_eq` takes its arguments by value, as any call does: a number, a `Str` or a byte view `s.as_bytes()` is copied, and a value that owns memory is moved in and dropped, which is the `Free` in its row (`Alloc`, which includes it, serves too). To compare values and keep them, or in a function whose row has no `Free`, compare borrows: `assert_eq_ref(&a, &b)`. A type of your own gets its text with `impl Debug for Point = DeriveDebug;` (`std::debug`). `expect_panic` catches the panic with `std::panic::catch_panic`, which installs a `raise` handler of `Panic` (lesson 6), so the destructors on the way run and the test goes on.

`weir test` interprets each test under the interpreter's monitors, with a fuel of one million steps (`--max-fuel <n>` raises it), and a loop pays a step an iteration, so a test over a large input runs out:

```weir
use std::test::{assert_eq};

// The sum of 1 through `n`, one addition at a time.
fn sum_to(n: u64) -> u64 with Panic {
    let t: u64 = 0;
    for k in 1..n + 1 { t += k };
    t
}

#[test]
fn small_sum() with Free, Panic {
    assert_eq(sum_to(100), 5050);
}

#[test]
fn large_sum() with Free, Panic {
    assert_eq(sum_to(1000000), 500000500000);
}
```

```text test
test small_sum: ok
test large_sum: FAILED
  outcome: inconclusive (fuel limit exhausted: per-run limit 1000000; raise it with `--max-fuel <n>`, or run it compiled, with no fuel: `weir test --native`)
  trace:
2 tests: 1 passed, 1 failed
```

`weir test --native main.weir` builds each test at `-O0` and runs it compiled, with no fuel, none of the interpreter's monitors (a failed bounds check or an overflow still panics) and on the host's files rather than the interpreter's overlay, and prints `test large_sum: ok` and `2 tests: 2 passed, 0 failed`. Keep a test over a full-size input full-size and run it there; small cases stay under `weir test`, where the monitors watch every step.

### A simulated network

`net_world(start, Draws::Seed(seed), net, body)` is `world` serving lesson 20's `Net` too: `Listener::bind`, `accept`, `Socket::connect`, `recv`, `send` and every close go to an in-memory network inside the process, not to the operating system. The authority to use that network is the root effect `Loopback`, beside lesson 20's `Sys` and `Reactor`, so `main` names it. `stop()` is the op of `Tasks` lesson 20's `Blocking` and `Evented` answer too: once the body or a task calls it, every op in flight is cancelled and the tasks still waiting are cleaned up. The module below has an echo server, `serve`, which accepts one connection and sends back the four bytes it reads, a client, `ping`, which sends `ping` and answers how many bytes came back, and `exchange`, which runs both in a world: the body opens the listener and is the client, the server is a task. The body runs first and its tasks start only when it waits, so the server's task owns the listener (`spawn(move(l) || serve(l))`, as lesson 20's acceptor hands a task its connection) and closes it when it is done. Being `pub`, the three declare their bounds (lesson 17). `serve` and `ping` write `Net portable cross`, which replaces lesson 20's default whole: their tasks may run on another thread, but no op moves them, as none of `net_world`'s does (a bare `Net` would also admit lesson 20's executors, which do). `exchange` declares the bounds `net_world` itself declares.

```weir echo.weir
use std::ip::{SocketAddr};
use std::net::{Net, Socket, Listener};
use std::sim::{net_world, Network, Draws};

// Accepts one connection on `l`, which it owns, and sends back the four bytes it reads.
pub fn serve(l: Listener) with Net portable cross {
    {
        match l.accept(None) {
            Ok(s) => {
                let b = [0u8; 4];
                match s.recv(&mut b, None) {
                    Ok(4) => {
                        match s.send(&b, None) {
                            Ok(_) => event("echoed"),
                            Err(ConnectionReset) => event("send reset"),
                            Err(_) => event("send failed"),
                        }
                    },
                    _ => event("recv failed"),
                }
            },
            Err(_) => event("accept failed"),
        }
    } on_abort { event("server cancelled") }
}

// Connects to `port`, sends `ping` and answers how many bytes came back, -1 on a failure.
pub fn ping(port: u16) -> Int with Net portable cross {
    let Ok(s) = Socket::connect(SocketAddr::loopback(port), None) else { return -1 };
    let b = [b'p', b'i', b'n', b'g'];
    let Ok(4) = s.send(&b, None) else { return -1 };
    match s.recv(&mut b, None) {
        Ok(n) => n.wrap::<Int>(),
        Err(_) => -1,
    }
}

// One echo on `port` under `seed` and `net`: the body is the client, the server a task.
pub fn exchange(port: u16, seed: Int, net: Network) -> Int with
    Alloc {alloc: tail} portable,
    Loopback portable,
    Panic,
{
    net_world(0, Draws::Seed(seed), net, || {
        let Ok(l) = Listener::bind(SocketAddr::loopback(port), 8) else { return -1 };
        spawn(move(l) || serve(l));
        ping(port)
    })
}
```

```weir
use std::sim::{Network};
use echo::{exchange};

fn main() -> Int with Alloc, Loopback, Panic {
    let calm = Network { fail: 0, short: 0, latency: 0, cut: 0 };
    let a = exchange(7000, 1, calm);
    let b = exchange(7000, 2, calm);
    a * 10 + b
}
```

```text
outcome: value 44
trace: echoed, echoed
```

Both runs echo four bytes; the second listens on the port the first server closed. Under a `Network` of zeros every op completes whole and in zero virtual time. Which of the ops that can complete does so next is drawn from the seed, as `world` draws among the tasks due at one tick, so a seed is one order of the network, and `weir explore`, for which a real device's order is a choice to explore, finds one path:

```text explore
paths: 1 (all), inconclusive: 0
outcome: every path ends in an outcome
  value 44: 1 paths
```

`Network`'s fields say how the network misbehaves, each from the seed. Of a hundred completions of an op that waits on a descriptor (`accept`, `connect`, `recv`, `send`), `fail` fail with `ConnectionReset` (`ECONNRESET`, 104); `short` of the other `recv`s and `send`s that could move more than one byte move fewer, so code that must move every byte loops until it has; and each completion comes up to `latency` ticks after the one before it. A fault is a draw like the order, so a seed is one history of the network, failures included, and a failure found once comes back whenever its seed runs. That makes a `#[test]` over a world deterministic. `weir test main.weir` runs each `#[test]` function as a program of its own; here `main` calls `seeded_reset` as well, after the two runs it pins:

```weir
use std::sim::{Network};
use std::test::{assert_eq};
use echo::{exchange};

#[test]
fn seeded_reset() with Alloc, Loopback, Panic {
    let faulty = Network { fail: 30, short: 0, latency: 0, cut: 0 };
    assert_eq(exchange(7000, 24, faulty), 0);
    assert_eq(exchange(7000, 10, faulty), 4);
}

fn main() -> Int with Alloc, Loopback, Panic {
    let faulty = Network { fail: 30, short: 0, latency: 0, cut: 0 };
    let a = exchange(7000, 24, faulty);
    event("|");
    let b = exchange(7000, 10, faulty);
    seeded_reset();
    a * 10 + b
}
```

```text
outcome: value 4
trace: send reset, |, echoed, send reset, echoed
```

Under seed 24 the server's `send` is reset. Its error path runs and its `Socket`'s glue closes the connection, so `ping` reads end of stream: 0 bytes. Under seed 10 no draw fails and the four bytes come back. `seeded_reset` runs both again and meets the same two histories, so it returns, and `weir test main.weir` prints `test seeded_reset: ok` and `1 tests: 1 passed, 0 failed`.

With `latency`, the network takes virtual time, and `Clock` is the world's clock: `Net` includes `Tasks`, so `Clock.now()` reads the time the completions moved and `Clock.sleep(d)` parks a task on it. The world runs whichever is due first, a sleeper or the next completion, the sleeper on a tie. Here a watchdog task sleeps 30 ticks while the body echoes:

```weir
use std::ip::{SocketAddr};
use std::net::{Listener};
use std::time::{Clock};
use std::sim::{net_world, Network, Draws};
use echo::{serve, ping};

// The ticks one echo takes, beside a watchdog that wakes 30 ticks after it starts.
fn race(seed: Int) -> Int with Alloc, Loopback, Panic {
    net_world(0, Draws::Seed(seed), Network { fail: 0, short: 0, latency: 10, cut: 0 }, || {
        let Ok(l) = Listener::bind(SocketAddr::loopback(7000), 8) else { return -1 };
        let start = Clock.now();
        spawn(move(l) || serve(l));
        spawn(|| -> Unit {
            Clock.sleep(30);
            event("deadline")
        });
        if ping(7000) == 4 { event("pong") };
        Clock.now() -% start
    })
}

fn main() -> Int with Alloc, Loopback, Panic {
    let a = race(14);
    event("|");
    let b = race(7);
    a * 100 + b
}
```

```text
outcome: value 1545
trace: echoed, pong, deadline, |, echoed, deadline, pong
```

Under seed 14 the echo takes 15 ticks and `pong` beats the deadline; under seed 7 it takes 45 and the deadline passes first. Neither run takes real time, and seed 7 loses the race on every run.

A world in which every task waits on the network, with no sleeper and no op that can complete, can never move again. Below, the client reads before it sends, while the server waits to read. `net_world` then cancels every op in flight and runs each cancelled task's cleanup: its `on_abort` blocks, and the `Socket` and `Listener` glue that close its descriptors. Then it panics with its message, which the root's `Panic` makes a halt:

```weir
use std::ip::{SocketAddr};
use std::net::{Listener, Socket};
use std::sim::{net_world, Network, Draws};
use echo::{serve};

fn main() -> Int with Alloc, Loopback, Panic {
    net_world(0, Draws::Seed(1), Network { fail: 0, short: 0, latency: 0, cut: 0 }, || {
        let Ok(l) = Listener::bind(SocketAddr::loopback(7000), 8) else { return -1 };
        spawn(move(l) || serve(l));
        let Ok(s) = Socket::connect(SocketAddr::loopback(7000), None) else { return -1 };
        let b = [0u8; 4];
        // Reads before it sends: the server is waiting to read too.
        {
            match s.recv(&mut b, None) {
                Ok(n) => n.wrap::<Int>(),
                Err(_) => -1,
            }
        } on_abort { event("client cancelled") }
    })
}
```

```text
outcome: halt "std::sim::net_world: deadlock: every task left waits on the network or on a key no task can wake" at 6:5
trace: client cancelled, server cancelled, fatal:std::sim::net_world: deadlock: every task left waits on the network or on a key no task can wake
```

A world deadlocks the same way when every task left waits on a key no task will wake: `world` and `net_world` cancel the waiting tasks and panic `deadlock`, and `weir run --coins <path> --explain-path` (or a failing `weir explore --stop-on-failure`) adds a `waiting at the deadlock:` line per task, with the op it waited in and where: `park in std::sync::Notify::notified at main.weir:13:9 in waiter ← task (…)`.

## 22. Text

Text is bytes until it is validated. `std::string::String` is an owned, growable string whose bytes are always UTF-8: `String::from_str` copies a literal (a literal may hold any character, or `\u{20AC}`), `push` appends one `char` (a `char` is never a surrogate, so it always encodes), and `from_utf8_bytes` copies bytes only once they validate. Lengths say their unit, `byte_len()` and `char_count()`, and there is no index that could cut a character in half: `get(lo, hi)` answers `None` unless both ends fall between code points. Formatting appends to a string you own: `push_fmt(&x)` runs `x`'s `Display` impl into the string, whose growth is the `Alloc` in your row, and nothing allocates behind your back. The root's `Stdout` prints; `weir run` shows what was printed before the outcome:

```weir
use std::string::{String, println};

fn main() -> Int with Alloc, Stdout {
    let s = String::from_fmt(f"naïve {42} + {7:03}");
    s.push('€');
    s.println();
    println(&s.char_count());
    s.byte_len().wrap::<Int>()
}
```

```text
naïve 42 + 007€
15
outcome: value 18
trace: 
```

`f"naïve {42} + {7:03}"` is an interpolated literal: its text, with each `{…}` hole's value written by its `Display` impl when a sink formats it (`{{` and `}}` write a brace), and `String::from_fmt` is the sink that keeps the text as a new `String`, so it needs the same `Alloc` (a literal printed straight away needs none, below). A hole may end in a format specification, Rust's: `{7:03}` pads with zeros to three digits, `{n:>8}` aligns right in eight characters, `{b:02x}` writes hexadecimal, `{x:?}` writes the value's `Debug` text. The string holds 15 characters in 18 bytes: `ï` takes two and `€` three. `println(&x)` formats into a window on the stack and writes it, so its row needs only `Stdout`; `s.println()` writes the bytes it already has. A `String` is `Display` itself, so a `{s}` hole takes one.

`Display` is how a type of yours prints. Its `fmt(&self) with Fmt` writes text by the effect `Fmt` (`put_str`, `put_char`, a field's own `fmt()`) and does nothing else: the handler around it, the *sink*, decides where the text goes, a string, standard output or a file's buffer. An `f"…"` is a borrowed `Display` value, no `String`: its holes are evaluated where it is written, once, and the text is formatted straight into the sink, so this program allocates nothing:

```weir
use std::string::{Display, Fmt, println, put_str};

struct Point: copy {
    x: Int,
    y: Int,
}

impl Display for Point {
    fn fmt(&self) with Fmt {
        put_str("(");
        self.x.fmt();
        put_str(", ");
        self.y.fmt();
        put_str(")")
    }
}

fn main() -> Int with Stdout {
    let p = Point { x: 3, y: -4 };
    println(&p);
    println(f"p = {p}, twice: {p.x *% 2}");
    0
}
```

```text
(3, -4)
p = (3, -4), twice: 6
outcome: value 0
trace: 
```

Because `fmt` can do nothing but write text, a sink may run it twice: `push_fmt` formats into the string's spare capacity and, when that is short, grows the string once and formats again, and `std::fs::BufferedWriter::write_fmt` formats into its file buffer, writes the buffer when the text does not fit, and formats again.

Floats format to the shortest digits that read back as the value, laid out as `weir run` prints a float outcome; a precision, `{x:.2}`, rounds to that many fraction digits instead, and `{x:e}` writes an exponent:

```weir
use std::string::{println};

fn main() -> Int with Stdout {
    let name = "widgets";
    let count = 3;
    let ratio = 0.1 + 0.2;
    println(f"{name}: {count} ({ratio})");
    println(f"ratio {ratio:.2}, {ratio:.3e}");
    println(f"{1e16} {1.5e-7} {-0.0} {2.5f32}");
    0
}
```

```text
widgets: 3 (0.30000000000000004)
ratio 0.30, 3.000e-1
1e16 1.5e-7 -0.0 2.5
outcome: value 0
trace: 
```

A `String`'s borrowed view is its bytes, `&[u8]`, so a byte view's methods (`std::bytes`' functions: `find`, `trim`, `starts_with`, `split`, `lines`, `split_once`, `parse_int` and its inverse `fmt_int`, and the ASCII ones: `eq_ignore_ascii_case`, `make_ascii_lowercase` in place, `to_ascii_lowercase` into a new `Buf<u8>`; and the byte's own `is_ascii_digit`, `is_ascii_whitespace`) work on `s.as_bytes()`, a `String` has `to_ascii_lowercase` and `make_ascii_lowercase` of its own, and `std::cmp`'s `Eq`, `Ord` and `Hash` for `&[u8]` serve it: equal text hashes alike in any holder. A word count splits the bytes at spaces, validates each word into a `String` key and counts it. `b.split(sep)` answers a lending cursor that `for` pulls: each field is a view of the bytes, no copy, good until the next is pulled (`b.lines()` is the same over lines, and `b.split_once(sep)` answers the two sides of the first `sep`, both usable together). A cursor also takes `filter` and `take`, which lend on, and `map`, which makes a value of each view and is an `Iterator` (`b.lines().map(|l| l.len()).sum()`; `std::lend`):

```weir
use std::string::{String, println};
use std::map::{HashMap};

fn main() -> Int with Alloc, Stdout {
    let text = String::from_str("the cat saw the dog and the cat");
    let counts: HashMap<String, Int> = HashMap::new();
    for word in text.as_bytes().split(b' ') {
        let Ok(w) = String::from_utf8_bytes(word) else { continue };
        match counts.get_mut(&w) {
            Some(c) => *c +%= 1,
            None => {
                counts.insert(w, 1);
            },
        }
    };
    let the = String::from_str("the");
    if let Some(c) = counts.get(&the) { println(c) };
    counts.len().wrap::<Int>()
}
```

```text
3
outcome: value 5
trace: 
```

`the` appears three times among five distinct words. The binary `weir build` makes prints the same lines and nothing else: a native binary is a plain program, its stdout what the program writes to `Stdout`, its `Stderr` on stderr and its outcome the exit status (0 for a value), and run with `WEIR_RT=--report` in its environment it prints the outcome and trace lines too, as `weir run` does.

Try it: replace `String::from_utf8_bytes(word)` with `String::from_str(word)`. `from_str` copies a literal and cannot fail, so it answers a `String`, not a `Result`, and the `let Ok(w) = … else` on it is ``error[S-Type]: a variant of `Result` where `String` is matched`` (at `main.weir:8:13`): bytes become text only through validation.

## 23. Closures and iterators

Lesson 16 passed closures two ways: a `fn(…)` parameter borrows a closure for the one call it is passed to, and a `Box<dyn Fn(A) -> R>` keeps one at the price of an allocation and a dispatch per call. The third way keeps a closure by value with neither. A type parameter bounded by `F: Fn(A) -> R` (`std::fun`'s traits `Fn0` to `Fn3`, one per number of parameters) takes a closure literal as a value of a struct of its own, whose fields are what the closure captures, and `f(x)` calls it directly, through the bound's method `call`:

```weir
use std::fun::{};

fn apply_twice<F: Fn(Int) -> Int>(f: F, x: Int) -> Int with F::E {
    let y = f(x);
    f(y)
}

fn main() -> Int {
    let calls = 0;
    let k = 10;
    let r = apply_twice(
        |x| {
            calls +%= 1;
            x *% k
        },
        3,
    );
    r +% calls
}
```

```text
outcome: value 302
trace:
```

Each capture is decided by what the body does with the local. `k` is a copyable value it only reads, so the struct holds a copy; `calls` is written, so the struct holds `&mut calls` until the closure's last call, and `main` reads `calls` after that. A local only read that is not copyable is borrowed `&`. There is no `FnMut` or `FnOnce`: `call` takes `&mut self`, so `f(x)` borrows `f` for the call, and every closure is one of these structs. The effects a closure's body performs, `Panic` among them when its arithmetic may trap, are its trait's associated row `F::E`, and `with F::E` on `apply_twice` says that calling `f` performs them: the capabilities are supplied where `apply_twice` is called, from `main`.

Try it: delete `with F::E` and multiply with the trapping `*` inside the closure. `apply_twice` now calls `f` without the row its body needs:

```weir
use std::fun::{};

fn apply_twice<F: Fn(Int) -> Int>(f: F, x: Int) -> Int {
    let y = f(x);
    f(y)
}

fn main() -> Int with Panic {
    let k = 10;
    apply_twice(|x| x * k, 3)
}
```

```text
error[S-Cap]: no `F::E` capability in scope; 1 other use in `apply_twice` needs `F::E` too
 --> main.weir:4:13
  |
4 |     let y = f(x);
  |             ^^^^
note: `F::E` is needed here too
 --> main.weir:5:5
  |
5 |     f(y)
  |     ^^^^
```

The third way has one limit: nothing may wait in such a closure, so none reads a file, sleeps or receives, nor does the closure of an iterator's `map`. A function whose callback waits takes it the first way, `f: fn(A) -> R`, or its caller writes a `for` loop (docs/idioms.md §23).

`Option` and `Result` call their closure before they return, so they take it the first way, as a `fn(…)` parameter, and the closure may use the capabilities where it is written: `Some(41).map(|x| x + 1)` traps under `main`'s `Panic`. `map` transforms the value if there is one, `filter` keeps it only if a test holds, `map_err` transforms the error, and `unwrap_or_else` makes a fallback only when it is needed; each closure may read `main`'s locals:

```weir
fn main() -> Int {
    let base = 10;
    let some: Option<Int> = Some(4);
    let parsed: Result<Int, Str> = Err("not a number");
    let a = some.map(|x| x +% base).filter(|x| *x > 12).unwrap_or(0);
    let b = parsed.map_err(|_m| 1).unwrap_or_else(|code| base *% code);
    a +% b
}
```

```text
outcome: value 24
trace:
```

The others are `and_then` and `or_else`, which chain a step that may itself fail, `ok_or_else`, and the tests `is_some_and`, `is_ok_and` and `is_err_and`. Their own rows are empty; a fallback that allocates or logs does so with the capabilities in scope where it is written.

Iterators are built from these closures. `std::iter`'s `Iterator` trait has one required method, `next(&mut self) -> Option<Self::Item>`, and provided methods that adapt an iterator (`map`, `copied`, `filter`, `enumerate`, `zip`, `take`, `skip`, `chain`, `take_while`, `skip_while`, `step_by`) or consume it (`fold`, `count`, `any`, `all`, `min`, `max`, `find`, `position`, `last`, `nth`, `for_each`, `sum`, `collect`):

```weir
fn main() -> Int with Panic {
    (0..10).iter().map(|x| x *% x).filter(|x| *x % 3 == 0).sum()
}
```

```text
outcome: value 126
trace:
```

`0..10` is a range value, which is copyable and is not itself an iterator; `.iter()` makes one, so a range can be iterated more than once. Each adapter returns a struct holding the iterator before it and its closure (`map` returns `Map<RangeIter<Int>, …>`), and nothing runs until `sum` pulls. `sum` halts with "integer overflow" if the total leaves `Int`, as `+` does, so `main` has `Panic` in its row; `wrapping_sum()` is the `+%` form, for a checksum or a hash. `*x % 3` needs no `Panic` although the closure has none: `%` by a positive literal cannot fail, whatever `*x` is. `weir build -O` compiles the chain to the loop you would write by hand: every `next` and `call` is inlined, and nothing is allocated.

`for x in it` pulls from any iterator. `enumerate` and `zip` yield a tuple, `(index, item)` and `(a, b)`, which a `for` pattern takes apart, and `collect` gathers the items into a `Buf` with the `Alloc` in scope:

```weir
fn main() -> Int with Alloc {
    let v = (1..=5).iter().map(|x| x *% 10).collect();
    let s = 0;
    for (i, x) in v.iter().enumerate().skip(1).take(3) { s = s +% i.wrap::<Int>() *% *x }
    let odd = v.iter().filter(|x| **x % 20 != 0).count();
    s +% odd.wrap::<Int>()
}
```

```text
outcome: value 203
trace:
```

`v` holds 10 to 50. The loop skips index 0 and takes the next three: `1 * 20 + 2 * 30 + 3 * 40` is 200, and three elements are not multiples of 20. `v.iter()` lends each element as a `&Int`, as Rust's does, so the elements may be of any type, and `filter`'s predicate gets a borrow of that item, a `&&Int`; `v.iter().copied()` pulls copies of `copy` elements instead. The iterator and each item borrow `v`, so a `v.push` inside the loop is R-Loan.

To change elements in place, borrow them instead. `for x in &mut v` binds `x` to `&mut` each element in turn, over a `Buf`, a slice, an array, or a `Deque` (any type with `len()` and `get_mut(i)`); it is a counted loop, so `realtime` code may write it. `v.iter_mut()` is the same visit as a lending cursor that the `for` pulls: each `x` is good until the next pull, so the cursor's adapters are those that let each item go first: `filter` and `take` lend on (`for x in v.iter_mut().filter(|x| *x > 0) { … }`), `map` makes a value of each and is an `Iterator`, and `for_each` visits each (`std::lend`; a `Deque`'s cursor too, `d.iter_mut().filter(…)`; a `HashMap`'s none yet). A `HashMap`'s values change in place the same way: `for (k, x) in &mut m` pulls the map's `m.iter_mut()` cursor, whose items pair each key, borrowed, with its value, borrowed `&mut`. Its pull loop is not `realtime`; the callback `m.for_each_mut(|k, x| …)` is the same visit for `realtime` code:

```weir
use std::buf::{Buf};
use std::deque::{Deque};
use std::map::{HashMap};

fn main() -> Int with Alloc {
    let v: Buf<Int> = Buf::new();
    v.push(1);
    v.push(2);
    for x in &mut v { *x = *x *% 10 };
    for x in v.iter_mut() { *x = *x +% 1 };
    let d: Deque<Int> = Deque::new();
    d.push_back(4);
    d.push_front(3);
    for x in &mut d { *x = *x *% 100 };
    let m: HashMap<Int, Int> = HashMap::new();
    m.insert(5, 1000);
    for (k, x) in &mut m { *x = *x +% *k };
    let s = 0;
    for x in &v { s = s +% *x };
    for x in &d { s = s +% *x };
    m.for_each(|_: &Int, x: &Int| { s = s +% *x });
    s
}
```

```text
outcome: value 1737
trace:
```

`v` becomes 11 and 21, `d` 300 and 400, and the map's one value 1005: 1737 in all.

The consumers that search answer an `Option`, which prints as it is written. `find(p)` and `position(p)` pull no further than the first item `p` accepts, and `nth(n)` no further than index `n`; `min`, `max` and `last` pull every item. `take_while(p)` and `skip_while(p)` keep or drop the items before the first that `p` rejects, and `step_by(n)` keeps the first item and then every `n`th. An answer holding a `&Int` item is turned into a value with `Option`'s `copied()`, and `max` compares copies, `xs.iter().copied()`:

```weir
use std::string::{println};

fn main() with Stdout {
    let xs = [3, 1, 4, 1, 5];
    println(&xs.iter().copied().max());
    println(&xs.iter().find(|x| **x > 3).copied());
    println(&xs.iter().position(|x| *x == 9));
    println(&xs.iter().take_while(|x| **x != 4).last().copied());
    println(&xs.iter().step_by(2).nth(1).copied());
    let squares = (1..10).iter().map(|x| x *% x);
    println(&squares.step_by(4).last());
}
```

```text
Some(5)
Some(4)
None
Some(1)
Some(4)
Some(81)
outcome: value ()
trace:
```

`step_by` has no `Panic` to report a step of zero with, as Rust's does, so its signature says `requires 0 < n` and the caller shows it (lesson 12): a literal `2` does. For now that fact is read only when the iterator before `.step_by` is a local or comes straight from a collection, as `xs.iter()` does, so a chain built by other calls is bound with `let` first, as `squares` is; written in one chain, `(1..10).iter().map(|x| x *% x).step_by(4)` is R-EntryFact.

A type becomes an iterator by naming its item type and writing `next`; every provided method then comes with it. A function generic over iterators bounds the item type with `where`, since no type parameter list can name it, and writes `with I::E`, the row of the closures the iterator's adapters call when it is pulled:

```weir
use std::iter::{Iterator, Sum};

struct Countdown {
    n: Int,
}

impl Iterator for Countdown {
    type Item = Int;

    fn next(&mut self) -> Option<Int> {
        if self.n > 0 {
            let x = self.n;
            self.n = x -% 1;
            Some(x)
        } else {
            None
        }
    }
}

fn total<I: Iterator>(it: I) -> I::Item with I::E, Panic where I::Item: Sum + copy {
    it.sum()
}

fn main() -> Int with Panic {
    let squares = total(Countdown { n: 4 }.map(|x| x *% x));
    let digits = Countdown { n: 3 }.fold(0, |acc, x| { *acc = *acc *% 10 +% x });
    squares +% digits
}
```

```text
outcome: value 351
trace:
```

`total` sums any iterator whose items are summable and copyable: `I::Item` is the iterator's item type, and `where I::Item: Sum + copy` is the bound `sum` itself declares, and `Panic` is in `total`'s row because `sum` traps on overflow. The squares of 4, 3, 2 and 1 add to 30, and `fold` steps its accumulator in place to build 321.

A type of your own is summed by implementing `Sum` with its three operations: `zero`, the sum of no items; `checked_plus`, the sum or `None` when it overflows, which `sum` turns into its "integer overflow" halt; and `wrapping_plus`, which `wrapping_sum` adds with (`Product`'s are `one`, `checked_times` and `wrapping_times`). std has no `checked_sum`, nor does Rust's; `checked_plus` writes one, a total the caller handles:

```weir
use std::iter::{Iterator, Sum};

struct Money: copy {
    cents: Int,
}

impl Sum for Money {
    fn zero() -> Money {
        Money { cents: 0 }
    }

    fn checked_plus(self, o: Money) -> Option<Money> {
        Some(Money { cents: self.cents.checked_add(o.cents)? })
    }

    fn wrapping_plus(self, o: Money) -> Money {
        Money { cents: self.cents +% o.cents }
    }
}

fn checked_sum<I: Iterator>(it: I) -> Option<I::Item> with I::E where I::Item: Sum + copy {
    let s = I::Item::zero();
    for x in it {
        let Some(t) = s.checked_plus(x) else { return None };
        s = t
    };
    Some(s)
}

fn main() -> Int with Panic {
    let bills: [Money; 3] = [Money { cents: 250 }, Money { cents: 1000 }, Money { cents: 75 }];
    let total = bills.iter().copied().sum();
    let huge: [Money; 2] = [Money { cents: Int::MAX }, Money { cents: 1 }];
    if checked_sum(huge.iter().copied()).is_none() { total.cents } else { 0 }
}
```

```text
outcome: value 1325
trace:
```

Try it: an adapter that passes items over (`filter`, `skip`, `zip`'s leftover, `take_while`, `skip_while`, `step_by`) destroys them with what its source's row supplies, so `xs.into_iter().skip(1)` drops owned `String`s; a consumer that drops items (`count`, `find`, `last`, `min`, `max`, `nth`) needs them to be `forget`, because its row holds no `Free` to destroy them with (yet). Skipping values of a struct with the default `destruct` kind runs; counting them is refused:

```weir
use std::iter::{Iterator};

struct Tok {
    n: Int,
}

struct Toks {
    n: Int,
}

impl Iterator for Toks {
    type Item = Tok;

    fn next(&mut self) -> Option<Tok> {
        if self.n < 3 {
            self.n +%= 1;
            Some(Tok { n: self.n })
        } else {
            None
        }
    }
}

fn main() -> Int {
    let s = 0;
    for t in (Toks { n: 0 }).skip(1) { s = s +% t.n }
    s +% (Toks { n: 0 }).count().wrap::<Int>()
}
```

```text
error[R-TypeBound]: `Tok` is `destruct`, which does not satisfy `Item: forget` of `Iterator::count`
  --> main.weir:27:10
   |
27 |     s +% (Toks { n: 0 }).count().wrap::<Int>()
   |          ^^^^^^^^^^^^^^^^^^^^^^^
```

Declare `struct Tok: forget { … }` and it runs: `outcome: value 8`.

## 24. Files and the process

A command-line tool reads the files its arguments name, writes others, and tells whoever ran it how it went. Weir takes Rust's shape for this (a file is a handle owning a descriptor, an error is a `Result`, `main` returns a status), with the authority handed down instead of ambient. There is no `open(path)` that reaches the whole disk: every path is resolved *beneath* a directory, a `Dir`, the code was handed, so a function reaches only the files under the directories its arguments name (R-Path is the rule), and a path that would leave its directory, an absolute one or a `..` past it, fails with `LeavesDirectory` (`EXDEV`), whose text says so. Paths, arguments and environment variables are bytes, `&[u8]`, never text forced to be UTF-8, and there is no path type. The environment is a snapshot taken when the process starts, which nothing writes. Closing a file reports its error, and an early exit still runs every cleanup.

`std::fs` declares the effect `Fs` and three handles over it, each method answering a `Result` whose error is a `std::error::ErrorKind`, as lesson 20's network functions do. A `Dir` is a directory: it opens what is beneath it by method, and the method says what the handle may do, never flags: `open(path)` answers a `Reader`; `open_rw`, `truncate`, `open_or_create`, `create` and `create_new` answer a `Writer` over a file that must exist (its bytes kept, or emptied), may be missing (kept, or emptied), or must not exist; `open_dir(path)` answers a `Dir`. A `Dir` also makes, removes, renames and lists names (`mkdir`, `remove`, `rename`, `names`, sorted), and `read_all(path)` reads a whole file into a `Buf<u8>` and `write_all(path, data)` replaces one. A `Reader` reads (`read_at`, `size`, `read_to_end`). A `Dir` and a `Reader` close themselves when dropped: their close has nothing to say. A `Writer` writes (`write_all` at its cursor, `write_at` at an offset, `sync`, which makes what was written durable, `fdatasync`; lesson 26), and it is `linear`: its `close()` consumes it and answers `Result<Unit, ErrorKind>`, whether the bytes reached the device, so a write the disk refused after accepting it is seen, not dropped by a destructor. `std::memfs`'s `MemFs` serves `Fs` from an in-memory tree that starts empty, the same on every run and every backend, and its effect `MemTree` adds one op, which `root()` performs: the tree's root directory. Only the code that installs `MemFs` can ask for it:

```weir
use std::fs::{Dir, Fs};
use std::error::{ErrorKind};
use std::memfs::{MemFs, root};

// Writes `notes.txt` beneath `dir` in two writes, and closes it: whether the bytes reached the
// device.
fn save(dir: &Dir) -> Result<Unit, ErrorKind> with Fs {
    let f = dir.create(b"notes.txt")?;
    f.write_all(b"one\ntwo\n")?;
    f.write_all(b"end\n")?;
    f.close()
}

// The lines of `path` beneath `dir`, or the error that stopped the read.
fn line_count(dir: &Dir, path: &[u8]) -> Result<Int, ErrorKind> with Fs, Alloc portable {
    let b = dir.read_all(path)?;
    let n = 0;
    for _ in b.lines() { n +%= 1 };
    Ok(n)
}

fn main() -> Int with Alloc, Loopback, Panic {
    with MemFs(slots());
    let d = root().expect("a root");
    match save(&d) {
        Ok(_) => event("written"),
        Err(_) => event("write failed"),
    };
    let names = d.names().expect("the names");
    let lines = line_count(&d, b"notes.txt").expect("the lines");
    match line_count(&d, b"gone.txt") {
        Ok(_) => (),
        Err(NotFound) => event("gone.txt: NotFound"),
        Err(_) => event("other error"),
    };
    names.len().wrap::<Int>() * 100 + lines
}
```

```text
outcome: value 103
trace: written, gone.txt: NotFound
```

The tree holds one name, and `notes.txt` has three lines (`b.lines()` cuts the bytes at each `\n`, and a last line needs none); the missing file is `Err(NotFound)`, Linux's `ENOENT`. `line_count` is written `with Fs` and reaches only `dir`: nothing in it could name another directory. Paths are byte strings, `b"notes.txt"`. `?` on a `Result` in a function that returns one returns its `Err`. `d` closes itself where `main` ends, under `MemFs` still, and each `Fs` op may abort (a handler may cancel it) without anything to guard: a `Dir` is dropped on that path too. `f` in `save` is the one handle whose close matters, so `save` closes it last and answers what the close said. A `Writer` is abandoned automatically on every path that aborts or leaves by a `?` while it is open (`#[on_abort = abandon]`, lesson 8's canonical consumer): closed, its answer dropped, since an error is already on its way out.

Try it: delete `save`'s last line, `f.close()`, and end it `Ok(())`. Nothing closes `f` on the normal path, and its close could have failed: ``error[R-Linear]: linear value `f: std::fs::Writer` is not consumed before its scope ends`` (at `main.weir:8:5`).

A real program gets its first directory from the root: `cwd()`, `with Sys`, opens the working directory, `named(path)` the one a path of the command line's lies in, wherever that is, and `std::fs`'s `Blocking` serves `Fs` with one system call per op (`Evented` submits each op to the reactor instead, as lesson 20's executors do for `Net`). The root also supplies two effects of the prelude. `Env.arg(i, &mut b)` copies the `i`th argument (0 is the first after the program's name) into `b` as far as it fits and answers its whole length, `Err(2)` past the last; `Env.var(name, &mut b)` reads an environment variable the same way; `std::env` wraps both into `Buf<u8>`s, `arg(i)` and `var(name)`, and `args_len()` counts the arguments. A `Buf<u8>` `p` lends its bytes as `&p[..]`, a `&[u8]`, so an argument goes straight where a path is taken. `main` may return the prelude's `ExitCode { code }`, and the run ends with that status: `ExitCode::SUCCESS` is 0 and `ExitCode::FAILURE` 1, as in Rust; deeper down, `Exit.exit(code)` unwinds all of `main`, running its guards, and ends the run so too. Here is a small `wc`, which prints the lines of each file its arguments name:

```weir
use std::env::{arg, args_len};
use std::fs::{Blocking, Fs, named};
use std::error::{ErrorKind};
use std::scan::{count};
use std::string::{print};

// The newlines in the file `path` of the command line.
fn lines(path: &[u8]) -> Result<usize, ErrorKind> with Fs, Sys {
    let (dir, rest) = named(path)?;
    let f = dir.open(rest)?;
    let chunk = [0u8; 4096];
    let at = 0usize;
    let n = 0usize;
    loop {
        let k = f.read_at(&mut chunk, at)?;
        if k == 0 { return Ok(n) };
        n +%= count(&chunk[..k], 0, b'\n');
        at +%= k
    }
}

fn main() -> ExitCode with Sys, Env, Alloc, Stdout, Stderr {
    let n = args_len();
    if n == 0 {
        Stderr.write("usage: wc file...\n");
        return ExitCode::from(2)
    };
    let failed = false;
    with Blocking {
        for i in 0..n {
            let Some(p) = arg(i) else { continue };
            match lines(&p[..]) {
                Ok(k) => {
                    print(f"{k} ");
                    Stdout.write_bytes(&p[..]);
                    Stdout.write("\n")
                },
                Err(_) => {
                    Stderr.write("wc: cannot read a file\n");
                    failed = true
                },
            }
        }
    };
    if failed { ExitCode::FAILURE } else { ExitCode::SUCCESS }
}
```

```text
outcome: exit 2
trace: stderr:usage: wc file...
```

The examples run in the simulated world and are given no arguments, so this one writes its usage to the root's `Stderr` and ends `exit 2`. `weir run` reports each `Stderr` write as a `stderr:` trace event, its line's final `\n` left to the trace's `, `. On the command line, `weir run wc.weir -- a.txt b.txt` passes the arguments after `--`, relative to the directory you run it in, absolute or through `..`: for two files of two lines and one it prints `2 a.txt` and `1 b.txt` and ends `outcome: exit 0`, and a missing file writes its diagnostic, the others are still counted, and the run ends `outcome: exit 1`, which is also `weir run`'s exit status. `weir build wc.weir -o wc` makes it a plain program: `./wc a.txt b.txt` prints only the two lines, the diagnostic goes to stderr, and the exit status is the `ExitCode`, as for any Unix tool. Every argument is the program's, `--report` included; the runtime's own flags come from the environment variable `WEIR_RT`, so `WEIR_RT=--report ./wc a.txt b.txt` adds the outcome and trace lines `weir run` prints. `p.as_bytes()` borrows `p`, so `p` cannot change while the view lives: a `push` onto it in between is an error. `examples/wc.weir` is the full tool, which counts lines, words and bytes and prints them as GNU `wc` does, a total line included, and a `#[test]` that runs its counting function under `MemFs` against files it makes: `weir test examples/wc.weir`.

A filter reads standard input instead. The root supplies `Stdin`, a prelude effect beside `Stdout` and `Stderr`: `Stdin.read(&mut b)` copies the next bytes there are into `b`, `Stdin.read_line(&mut b)` those up to and including the next `\n`, and each answers the count, 0 at the end of the input. `std::io`'s `read_line(&mut buf)` appends the next line to a `Buf<u8>` and answers `Ok(true)`, or `Ok(false)` at the end, and `read_to_end(&mut buf)` appends the rest. The input is bytes, as given; `String::from_utf8` validates a line that should be text. `weir run` reads the process's stdin, and the simulated world sees an input at its end; `std::sim`'s `SimStdin(input, 0)` serves `Stdin` from bytes, so a test scripts what a filter reads:

```weir
use std::buf::{Buf};
use std::io::{read_line};
use std::sim::{SimStdin};

// Echoes each line of standard input and answers how many there were.
fn echo() -> Int with Stdin, Stdout, Alloc {
    let n = 0;
    let line: Buf<u8> = Buf::new();
    while let Ok(true) = read_line(&mut line) {
        n +%= 1;
        Stdout.write_bytes(&line[..]);
        line.clear()
    };
    n
}

fn main() -> Int with Alloc, Stdout {
    with SimStdin(b"one\ntwo\nthree\n", 0) { echo() }
}
```

```text
one
two
three
outcome: value 3
trace:
```

`echo` is written `with Stdin` and never names the simulation: drop the `with SimStdin` and put `Stdin` in `main`'s row, and `printf 'a\nb\n' | weir run echo.weir` echoes the two lines and ends `outcome: value 2`.

The root buffers standard input, so a line costs no system call (natively one `read` fills 64 KiB). A socket has no such buffer, and a `recv` answers whatever bytes have arrived, half a line or three. `std::io`'s `ReadBuffer` is that buffer for any source: `let r = ReadBuffer::new();`, then `r.next_line(|b| conn.recv(b, None))?` answers the next line as a view, `None` at the end, the closure reading the source whenever the 4096 bytes held run out. A line longer than the buffer is `Err(TooLong)`, so a peer that never sends a `\n` costs no memory; `r.read_line(&mut line, max, |b| conn.recv(b, None))` appends one of up to `max` bytes, and `r.read_exact(&mut body, |b| conn.recv(b, None))` reads the bytes that follow the lines. A whole file is simpler still: `read_all` it and loop over `std::bytes`'s `lines`.


### The row of a function over files

`line_count` above has `Alloc portable` in its row, and most programs of files have a word more. `Fs` alone admits an executor that moves a waiting task to another thread, so everything the function holds across a read must be able to move. A `BufWrite` around it is not, and the message asks for `Write: portable`, which that handler cannot be. `Fs local` says that the function goes on in the thread it started in:

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::io::{BufWrite, Write, write_fmt};
use std::memfs::{MemFs, root};
use std::string::{print};

// Writes the size and the name of each file of `dir`.
pub fn sizes(dir: &Dir) -> Result<Unit, ErrorKind> with Alloc portable, Fs local portable, Write {
    for entry in &dir.read_dir()? {
        let text = dir.read_all(entry.file_name())?;
        write_fmt(f"{text.len()} {entry.file_name()}\n")?
    };
    Ok(())
}

fn main() with Alloc, Loopback, Panic, Stdout {
    with MemFs(slots());
    let dir = root().expect("a root");
    dir.write_all(b"a", b"one").expect("a written");
    dir.write_all(b"b", b"three").expect("b written");
    let out: Buf<u8> = Buf::new();
    with BufWrite(&mut out) { sizes(&dir).expect("the sizes") };
    print(&out)
}
```

```text
3 a
5 b
outcome: value ()
trace:
```

`portable` is `pub`'s price: a `pub fn` is checked against its signature alone, so the signature says that its `Alloc` and its `Fs` may serve several threads, which std's file operations ask. Without `pub` the row is `Alloc, Fs local, Write`, and the checker works out the rest.

Try it: write `Fs` for `Fs local portable`. ``error[R-Bound]: `sizes` is `pub`, and its body needs `Write: portable` ``, and the `with BufWrite` in `main` is refused with it. docs/idioms.md §37 has the row for each kind of caller, and a name for it.

## 25. Searching for bugs

Lesson 21's worlds draw their schedule and their faults from a seed: one seed is one history, and a test that runs a few seeds runs the common case a few times. A bug that needs two rare things in a row (a reply lost, then the retry arriving in pieces) hides behind a seed nobody tried. `std::sim` can instead *search*: `Draws::Search(f)` in place of `Draws::Seed(s)` makes every draw the world makes a choice point of `weir explore`, and lets each path take at most `f` rare arms (a failed op, a short count, a full latency, a task run out of order). The program is the same; only the handler that answers the draws changed, so there is no simulation build, no `cfg` and no replacement crate (Rust's loom, madsim, turmoil and shuttle need one of those, because Rust's I/O and threads are ambient).

The module below is a deposit service and its client, as `examples/bank/bank.weir` has them. The server remembers the id of the last deposit it applied, so a client that lost a reply can send the deposit again and have it answered rather than applied twice. A request that arrives in pieces takes a second path, which reads the rest first; that path forgot the check.

```weir bank.weir
use std::ip::{SocketAddr};
use std::net::{Listener, Net, Socket};

// Sends all of `b`: false when the connection fails first.
pub fn send_all(s: &Socket, b: &[u8]) -> Bool with Net {
    let sent = 0;
    let ok = true;
    while ok && sent < b.len() {
        match s.send(&b[sent..], None) {
            Ok(k) => { if k == 0 || k > b.len() - sent { ok = false } else { sent = sent +% k } },
            Err(_) => ok = false,
        }
    };
    ok
}

// Fills `b` from its byte `got` on: false at end of stream or on a failure.
pub fn recv_from(s: &Socket, b: &mut [u8], got: usize) -> Bool with Net {
    let n = got;
    let ok = true;
    while ok && n < b.len() {
        match s.recv(&mut b[n..], None) {
            Ok(k) => { if k == 0 || k > b.len() - n { ok = false } else { n = n +% k } },
            Err(_) => ok = false,
        }
    };
    ok
}

// Serves deposits on `l`, which it owns, one connection at a time, until it is stopped. It
// remembers the id of the last deposit it applied, so a client that lost a reply may send the
// deposit again: a retry is answered, not applied twice.
pub fn serve(l: Listener) with Net {
    let balance = 0;
    let last = 0u8;
    let serving = true;
    while serving {
        match l.accept(None) {
            Ok(s) => {
                let open = true;
                while open {
                    let req = [0u8; 4];
                    match s.recv(&mut req, None) {
                        Ok(4) => {
                            // The whole request in one read.
                            if req[0] == b'+' && req[1] != last {
                                balance +%= req[2].wrap::<Int>();
                                last = req[1]
                            }
                        },
                        Ok(n) => {
                            if n == 0 || !recv_from(&s, &mut req, n) {
                                open = false
                            } else if req[0] == b'+' {
                                // The rest of a request that came in pieces.
                                balance +%= req[2].wrap::<Int>();
                                last = req[1]
                            }
                        },
                        Err(_) => open = false,
                    };
                    if open {
                        let reply = [0u8; 2];
                        reply[0] = if req[0] == b'+' { b'k' } else { b'=' };
                        reply[1] = balance.wrap::<u8>();
                        open = send_all(&s, &reply)
                    }
                }
            },
            // `Cancelled`: the blocking runtime is stopping.
            Err(Cancelled) => serving = false,
            Err(_) => (),
        }
    }
}

// Sends `req` on a new connection and reads the reply: the balance it reports, or -1 when the
// connection fails first.
fn call(port: u16, req: &[u8]) -> Int with Net {
    let Ok(s) = Socket::connect(SocketAddr::loopback(port), None) else { return -1 };
    let reply = [0u8; 2];
    if send_all(&s, req) && recv_from(&s, &mut reply, 0) { reply[1].wrap::<Int>() } else { -1 }
}

// Sends `req` until a reply comes back, at most three times: the balance, or -1. Each retry is
// an event, so a run's trace shows the replies it lost.
fn retry(port: u16, req: &[u8]) -> Int with Net {
    let tries = 0;
    let got = -1;
    while got < 0 && tries < 3 {
        if tries > 0 { event("retry") };
        got = call(port, req);
        tries +%= 1
    };
    got
}

// Deposits `amount` under request id `id`: the balance after it, or -1.
pub fn deposit(port: u16, id: u8, amount: u8) -> Int with Net {
    let req = [b'+', id, amount, 0];
    retry(port, &req)
}

// The balance, or -1.
pub fn balance(port: u16) -> Int with Net {
    let req = [b'?', 0, 0, 0];
    retry(port, &req)
}

// The client's session: deposits 2 and 3, then reads the balance, 5 when each deposit was
// applied once; -1 when a call gave up.
pub fn client(port: u16) -> Int with Net {
    let a = deposit(port, 1, 2);
    let b = deposit(port, 2, 3);
    if a < 0 || b < 0 { -1 } else { balance(port) }
}
```

`send_all` and `recv_from` are written out because the bug lives in how a request that came in pieces is read. A program that only needs every byte through uses std's loops: `s.send_all(b, None)` and `s.recv_exact(b, None)` on a `std::net::Socket`, which answer `Ok(())` once all of `b` has moved, the op's own error when one fails, `WriteZero` for a send that moved nothing and `UnexpectedEof` when the peer closed mid-message (lesson 20's table).

`session` runs one client session against the server in a simulated network where one completion in a hundred fails and one in a hundred comes up short; `main` searches every history with at most two rare arms:

```weir
use std::ip::{SocketAddr};
use std::net::{Listener};
use std::sim::{net_world, Network, Draws};
use bank::{serve, client};

pub fn session(draws: Draws) -> Int with Alloc {alloc: tail} portable, Loopback portable, Panic {
    net_world(0, draws, Network { fail: 1, short: 1, latency: 0, cut: 0 }, || {
        let Ok(l) = Listener::bind(SocketAddr::loopback(7100), 8) else { return -1 };
        spawn(move(l) || serve(l));
        let b = client(7100);
        stop();
        b
    })
}

fn main() -> Int with Alloc, Loopback, Panic {
    let b = session(Draws::Search(2));
    if b != 5 && b != -1 {
        Panic.panic("the balance is wrong: a deposit was lost or applied twice")
    };
    b
}
```

```text
outcome: value 5
trace:
```

`weir run` takes the first answer of every draw: no fault, the oldest operation first, and the two deposits make 5. `weir explore --stop-on-failure` walks the other answers, the paths with the fewest rare arms first (every path with one before any with two), and stops at the first path that ends in a halt or an unwind:

```text explore --stop-on-failure
paths: 341 (stopped at failure), inconclusive: 0
coin: 7,13
rare arms: 2
  #7 fault: send failed (ECONNRESET) at bank.weir:8:15 in bank::send_all ← bank::serve (bank.weir:65:32) ← task (main.weir:8:26)
  #13 fault: send short: 1 of 4 bytes at bank.weir:8:15 in bank::send_all ← bank::call (bank.weir:81:8) ← bank::retry (bank.weir:91:15) ← bank::deposit (bank.weir:100:5) ← bank::client (bank.weir:112:13) ← closure (main.weir:9:17)
outcome: halt "the balance is wrong: a deposit was lost or applied twice" at 18:9
trace: retry, fatal:the balance is wrong: a deposit was lost or applied twice
```

The halt came on path 341, and no failing path has fewer rare arms: the search ran every path with fewer first. The `rare arms:` lines tell the story, one line per rare arm: the answer's index, the draw (`fault`, `delay`, `pick` or `part`), what it did to its operation, and where, in your own functions, innermost first, each caller with the point it called from, and the task at the bottom. The first failed the server's `send` of its reply: the deposit was applied and the reply lost, so the client sent it again (the `retry` event). The second made the client's `send` of that retry short, 1 of its 4 bytes, so the server's first `recv` got a piece and it took the second path, which applied the deposit a second time. A failed operation does nothing else: a failed `send` delivers none of its bytes, a failed `recv` takes none, a failed `connect` makes no connection, and the connection stays open on both ends, so its peer sees what the program does next (here the server closes it, and the client's `recv` reads end of stream). A short `send` delivers the first bytes of its buffer.

The `coin:` line names the path by its `true` answers: their indices in the run's sequence of answers, every other answer `false`, so they are the `#7` and `#13` of the rare arms. The path replays exactly: `weir run --coins 7,13 main.weir` takes those answers and then the first of every later draw; `--explain-path` prints the `rare arms:` lines of any path it replays.

```text explain 7,13
rare arms: 2
  #7 fault: send failed (ECONNRESET) at bank.weir:8:15 in bank::send_all ← bank::serve (bank.weir:65:32) ← task (main.weir:8:26)
  #13 fault: send short: 1 of 4 bytes at bank.weir:8:15 in bank::send_all ← bank::call (bank.weir:81:8) ← bank::retry (bank.weir:91:15) ← bank::deposit (bank.weir:100:5) ← bank::client (bank.weir:112:13) ← closure (main.weir:9:17)
outcome: halt "the balance is wrong: a deposit was lost or applied twice" at 18:9
trace: retry, fatal:the balance is wrong: a deposit was lost or applied twice
```

`--trace-steps` adds every step of the run on stderr, std's internals included, for when the story needs more than the rare arms (`choice #7 coin = true` inside `Searched.fault` is the first). The native binary replays the path too, given its runtime flags in the environment variable `WEIR_RT`: `weir build -O main.weir -o bank && WEIR_RT='--report --coins 7,13' ./bank` prints the same two lines (without `--report`, it writes `halt "the balance is wrong: …"` to stderr and exits 9, as `weir run` does), because a world on `Loopback` makes no choice but the program's.

Under `Search(1)` the same exploration ends after 43 paths with every one at 5: no single rare arm breaks the service. With the second path checking the id too (`} else if req[0] == b'+' && req[1] != last {`), `Search(2)` runs all 1060 histories with at most two rare arms, and every one ends at 5. A program that needs more paths or fuel than `weir explore` spends by default (below) is told which budget ran out, with the flag that raises it (`--max-paths`, `--total-fuel`), and gets the outcomes of the paths it ran, marked `partial`. A seed sweep is no substitute: each seed samples one history, and the two faults this bug needs are each one in a hundred. Twenty-five seeds, which the interpreter runs in under a fifth of a second, find nothing:

```weir
use std::ip::{SocketAddr};
use std::net::{Listener};
use std::sim::{net_world, Network, Draws};
use bank::{serve, client};

fn session(draws: Draws) -> Int with Alloc {alloc: tail} portable, Loopback portable, Panic {
    net_world(0, draws, Network { fail: 1, short: 1, latency: 0, cut: 0 }, || {
        let Ok(l) = Listener::bind(SocketAddr::loopback(7100), 8) else { return -1 };
        spawn(move(l) || serve(l));
        let b = client(7100);
        stop();
        b
    })
}

fn main() -> Int with Alloc, Loopback, Panic {
    let wrong = 0;
    let seed = 1;
    while seed <= 25 {
        if session(Draws::Seed(seed)) != 5 { wrong += 1 };
        seed += 1
    };
    wrong
}
```

```text
outcome: value 0
trace: retry, retry, retry
```

Three times a reply was lost and the client retried; none lost one *and* split the retry. Built natively the sweep is fast enough to try thousands of seeds a second: the first that finds the bug is seed 6099. The search found it in 341 paths, without guessing a seed range, and its `coin:` line is the shortest story of the failure it knows: two faults, named where they happened.

The server and the client never name the simulation. Their rows say `Net`, so the same `bank.weir` runs on lesson 20's runtimes over the operating system's sockets: `examples/bank/threads.weir` spawns them under `Blocking`, `examples/bank/io_uring.weir` under `Evented` (io_uring or epoll), and `weir build -O examples/bank/io_uring.weir -o bank && WEIR_RT=--report ./bank` prints `trace: balance 5`.

**Telling the search where to look.** `Search(f)` makes every draw a choice point: which completion lands first, a delay, a fault, a short count's size, a preemption. When you know which kind of thing breaks a program, `Draws::Scope(f, kinds)` searches only those: `kinds` adds up `ORDER` (another order than the oldest first), `DELAY` (a full latency), `FAULT` (a failed op or sync, a short count, a crash point, a cut), `SHORT` (a short count's size beyond its common one byte) and `PAUSE` (a preemption), and every draw of another kind takes its common answer and is no choice point. `Search(f)` is `Scope(f, EVERY)`. The bank's bug is two faults:

```weir
use std::ip::{SocketAddr};
use std::net::{Listener};
use std::sim::{net_world, Network, Draws, FAULT};
use bank::{serve, client};

fn session(draws: Draws) -> Int with Alloc {alloc: tail} portable, Loopback portable, Panic {
    net_world(0, draws, Network { fail: 1, short: 1, latency: 0, cut: 0 }, || {
        let Ok(l) = Listener::bind(SocketAddr::loopback(7100), 8) else { return -1 };
        spawn(move(l) || serve(l));
        let b = client(7100);
        stop();
        b
    })
}

fn main() -> Int with Alloc, Loopback, Panic {
    let b = session(Draws::Scope(2, FAULT));
    if b != 5 && b != -1 {
        Panic.panic("the balance is wrong: a deposit was lost or applied twice")
    };
    b
}
```

```text explore --stop-on-failure
paths: 233 (stopped at failure), inconclusive: 0
coin: 6,11
rare arms: 2
  #6 fault: send failed (ECONNRESET) at bank.weir:8:15 in bank::send_all ← bank::serve (bank.weir:65:32) ← task (main.weir:8:26)
  #11 fault: send short: 1 of 4 bytes at bank.weir:8:15 in bank::send_all ← bank::call (bank.weir:81:8) ← bank::retry (bank.weir:91:15) ← bank::deposit (bank.weir:100:5) ← bank::client (bank.weir:112:13) ← closure (main.weir:9:17)
outcome: halt "the balance is wrong: a deposit was lost or applied twice" at 18:9
trace: retry, fatal:the balance is wrong: a deposit was lost or applied twice
```

The same two faults, found in 233 paths rather than 341, because no path spends its arms reordering completions (the coin indices moved too: a draw left out is no choice point, so it takes no index). The other way round, `Scope(2, ORDER)` passes all 40 of its histories, and that pass is a narrow statement: no failure is reachable with at most two reorderings and every other draw at its common answer (no fault, no latency, no short count, no preemption). It says nothing of a history that needs a fault, as this one does. So a clean pass is stated with its budget and its scope: only `Search(f)`'s covers every kind of draw the world makes, and none says anything of a history with one rare arm more.

**Budgets.** `weir explore` stops after 100 000 paths, or once its paths have spent a billion fuel together, whichever comes first; either ends it `inconclusive` (exit 4) with a `budget:` line naming the flag that raises it, `--max-paths` or `--total-fuel`. One path may spend a million fuel (`--max-fuel` raises it); a path that spends it is counted `inconclusive`. A unit of fuel is one step of the interpreter, which runs millions a second (some fourteen million on a tight loop); `weir run`, one path, gives it a hundred million. That is enough for `Search(2)` over a program this size or a few times larger: a 220-line replicated counter (a client, a primary, a backup, three requests) runs all 8288 of its histories in under two seconds. The paths run on every core (`--jobs n` says how many at once), with the same paths, order and output as on one. Each `Search` level multiplies the paths, by about forty for that counter's `Search(3)` (380 101 paths, a minute and a quarter), so search with the smallest budget that reaches a bug, and raise it to see that no history with one more rare arm breaks the fix.

**Looking at the servers.** A test checks more than what its client was told when it reads the servers' own state. A task the world's body spawns may borrow `portable` state declared outside the body, an `atomic(0)` of the function that calls `net_world`, which outlives every task (`net_world`'s type says its `Net` is `inside(captures)`): pass `&hits` to the server, and read `hits.load(SeqCst)` once `net_world` has returned. A local declared inside the body is refused, because the body may return while its tasks still run: the error says so and names the two ways out, declaring it outside the call or moving it into the task.

**Faults the network cannot cause.** A *fault point* is one the program places itself, as FoundationDB's BUGGIFY does: it performs `Draw.fault(p)` from `std::rand` at a protocol state and, say, drops a reply when the answer is `true`. A world's tasks may capture its `Draw`, so `Searched` explores the point and `Sampled` takes it `p` times in a hundred; in production `main` installs `std::rand::Calm`, which never takes it, around `Evented` or `Blocking` (`tests/std/search_fault_point.weir`). The most useful such fault is a crash. `std::sim::crash_point(p)` crashes the node there, and `std::sim::node(|| primary(…))` runs a node's code again from the start after each crash: the crash unwinds the node, closing its connections as a dead process's close, its memory is lost, and its restart is its recovery path, which knows only what survived (state outside `node`'s closure, as a disk outlives a process). `tests/std/search_crash.weir` has a primary that acknowledges a repeated request at once, which is right unless it crashed between applying the request and forwarding it to its backup: no history of `Search(2)` without crash points breaks it, and with one `--stop-on-failure` finds it on path 10, explained as `#7 crash: the node crashed and restarts at search_crash.weir:80:29 in primary ← …`.

**What the search interleaves, and what it does not.** A world runs every task on one thread, so tasks interleave only where one gives up its turn: where it suspends (`sleep`, `yield_now`, `park`, a network or file op) and at a *preemption point*, `Tasks.preempt()`, where every `std::sync` wait (`Notify::notified`, and `Channel`'s waits through it) begins. Under `Search` a preemption is a rare arm like a fault: the other tasks ready at that time run first, which is what another thread of a real executor could do between your check and your wait. That finds the classic lost wake-up, a task that reads an atomic, sees nothing new and waits on a `Notify` whose `notify_all()` landed in between: `explore --stop-on-failure` reports `#1 preempt: the other ready tasks ran first at … in waiter` and the deadlock it caused (`tests/std/search_lost_wakeup.weir`). What it does *not* interleave: another task's work between two atomic operations (or two lock acquisitions) of one task with no suspension or preemption point between them, so a lost update by `load` then `store`, or a check under one lock and an act under the next, passes every path. A plain unsynchronised access is still caught on every path by the data-race monitor (lesson 14), and a wait built directly on `waker`/`park` gets its preemption point by calling `preempt()` where it begins to wait. Use `fetch_add`/`compare_exchange` for read-modify-write, register before you check (`notify_one()` keeps the wake-up), and treat a passing search as covering the interleavings above.

**A node is a process.** `node` runs its code as a process of the world (`std::sim::Nodes`, which `net_world`'s body has): every task the node's code spawns belongs to it, and a crash ends them all where they wait, closing their connections, before the node restarts; a node whose code returns ends its tasks too, as a `main` that returns does. So a server that spawns a task per connection can be crash-tested (`tests/std/search_node_tasks.weir`).

**A cut.** `Network { cut, … }` above 0 turns a failure between two nodes into a partition: a failure that falls on an op between two `node`s' processes isolates the op's process from every other node's for `cut` ticks instead, while the test's own tasks still reach it. Its ops toward the other nodes stall (they do not complete) and, when the cut heals, each one still stalled fails `ConnectionReset`, as a TCP connection does once its peer has been unreachable too long. One rare arm is enough to leave a deposed leader serving its clients while its peers have moved on, which a stale read needs. `tests/std/search_net_cut.weir` is a node asked by another node and by the test: under `Search(1)` its 20 histories end with both answered, the other node cut off (no answer after at least 30 ticks) while the test still got through, or one answer lost to a plain failure.

## 26. Searching storage for bugs

A storage engine's bugs are rarely on its happy path: they are in what a crash leaves on the disk. A write is in the operating system's memory, not on the disk, until a `sync` of its file (`fdatasync`) answers; a crash before that may lose it, keep it, or keep part of it, and two files' writes reach the disk in whatever order the kernel chose. A name (a file's creation, a `rename` over it, a `remove`) is a change to its directory, durable once the directory is synced. ALICE found sixty crash bugs in eleven widely used programs, most of them an update made durable before the data it names (ALICE, OSDI 2014; CrashMonkey, OSDI 2018, and TigerBeetle's VOPR search for the same class). `std::sim::disk_world` is a disk that crashes, searched as lesson 25's network is.

`disk_world(draws, disk, boot)` runs `boot`, a program from its start, with lesson 24's `MemTree` served by a simulated disk, a fresh directory of the tree that `root()` opens. `Disk { fail, short, full, crash }` says how often, of a hundred, it misbehaves: a `read_at`, `write_at` or `sync` fails with `InputOutputError` (`EIO`), a `write_at` with `StorageFull` (`ENOSPC`), a read or write moves fewer bytes, the machine crashes. A crash comes right before the first op after one that changed the disk (a write, a `sync`, an open that creates or truncates (`create`, `open_or_create`, …), a `mkdir`, `remove` or `rename`). It leaves the unsynced name changes, and then each file's unsynced writes, *lost* (as at the last sync: the common arm), *kept*, or *torn*: all but the last change, and of a last write its first half (the file cut there), its second half, or its first half with the file as long as if the write were whole (a byte not written reads as before, zero past the file's old end); and `boot` runs again on what it left, until a boot runs to its end: its value is the world's. A write is durable once a `sync` of its file or a `Writer`'s `close` answers, a name once a `sync` of its directory does. A failed `sync` leaves what it was to make durable readable but never durable, as Linux's has since 4.13: a `sync` retried after it succeeds without writing it, and any crash takes it back (its rare arm takes it back at once, as if the cache evicted it). Under `Search(f)` each crash, torn or kept outcome, eviction and failed or short op is a rare arm.

The store below is `examples/kvstore/store.weir`: a log of two-byte records, and an `index` file that says how many of them are committed, replaced by writing `index.tmp` and renaming it over `index`. A put appends its record, commits, then syncs the log. Its rows say `Fs` and `Alloc`, never the simulation; `log` is the `Writer` the store holds open across its puts, and `commit` replaces `index` with `Dir`'s `write_all`, which closes `index.tmp` and answers its close.

```weir store.weir
// A tiny log-structured key-value store (tutorial lesson 26): one source that runs on the real
// file system under `std::fs`'s blocking and evented runtimes (`threads.weir`, `io_uring.weir`)
// and on `std::sim`'s simulated disk (`search.weir`, `sweep.weir`), where `weir explore` searches
// its crashes for a bug.
//
// Keys are 0..16 and values bytes. `log` holds records of two bytes, a key then its value, and
// `index` one byte: how many of `log`'s records are committed. A put appends its record to the
// log, makes it durable with `sync`, and commits it by replacing `index`: the new count is
// written whole to `index.tmp`, which its `Writer::close` makes durable, then renamed over `index`, and
// the directory is synced, which makes the rename durable (and the log's name, the first time).
// Opening the store replays the committed records; a record past them, from a put that crashed
// before its commit, is ignored, and the next put overwrites it.
use std::fs::{Dir, Fs, Writer};
use std::error::{ErrorKind};

// What `recover` answers when the index commits a record the log lacks: `Uncategorized(CORRUPT)`,
// `EUCLEAN`, "structure needs cleaning", as Linux's file systems answer for corruption they find.
pub const CORRUPT: Int = 117;

// The store as replaying its committed records left it: how many there are, and each key's
// value (0 for a key never put).
pub struct Store {
    n: usize,
    vals: [u8; 16],
}

// Opens the log in `dir` for the puts to append to, creating it the first time.
pub fn open_log(dir: &Dir) -> Result<Writer, ErrorKind> with Fs {
    dir.open_or_create(b"log")
}

// Replays the committed records in `dir`, or the error that stopped it.
pub fn recover(dir: &Dir) -> Result<Store, ErrorKind> with Fs, Alloc portable {
    let n = match dir.read_all(b"index") {
        Ok(b) => (b.as_bytes().get(0).copied() ?? 0).wrap::<usize>(),
        // No index: nothing was ever committed.
        Err(NotFound) => 0,
        Err(e) => return Err(e),
    };
    let s = Store { n: n, vals: [0u8; 16] };
    match dir.read_all(b"log") {
        Ok(b) => {
            let r: &[u8] = &b;
            if r.len() < n *% 2 { return Err(ErrorKind::Uncategorized(CORRUPT)) };
            for i in 0..n {
                let Some(k) = r.get(i *% 2).copied() else { continue };
                let Some(v) = r.get(i *% 2 +% 1).copied() else { continue };
                s.vals.set(k.wrap::<usize>(), v);
            }
        },
        Err(NotFound) => if n > 0 { return Err(ErrorKind::Uncategorized(CORRUPT)) },
        Err(e) => return Err(e),
    };
    Ok(s)
}

// Commits the first `n` records: `index` replaced, all at once, by one holding `n`, durably.
fn commit(dir: &Dir, n: usize) -> Result<Unit, ErrorKind> with Fs {
    let one: [u8; 1] = [n.wrap::<u8>()];
    dir.write_all(b"index.tmp", &one)?;
    dir.rename(b"index.tmp", b"index")?;
    // A rename is a directory's change: durable once the directory is synced.
    dir.sync()
}

// Puts `v` under key `k`: its record is appended to `log`, committed, and made durable. `Ok` once
// the put is durable; after an error the put may or may not be committed.
pub fn put(s: &mut Store, log: &Writer, dir: &Dir, k: u8, v: u8) -> Result<Unit, ErrorKind> with
    Fs,
{
    let rec: [u8; 2] = [k, v];
    log.write_all_at(&rec, s.n *% 2)?;
    commit(dir, s.n +% 1)?;
    log.sync()?;
    s.n +%= 1;
    s.vals.set(k.wrap::<usize>(), v);
    Ok(())
}

// The value under `k`, 0 if it was never put.
pub fn get(s: &Store, k: u8) -> u8 {
    s.vals.get(k.wrap::<usize>()).copied() ?? 0
}

// How many puts the store holds.
pub fn len(s: &Store) -> usize {
    s.n
}
```

The test boots the store on the simulated disk, checks what it recovered against what was acknowledged, and makes the puts still to do. What was acknowledged lives outside the world (`acked`), as the client of a real store would remember it; a boot learns nothing of the last but the disk:

```weir
use std::fs::{Dir, Fs, Writer};
use std::memfs::{MemTree, root};
use std::sim::{disk_world, Disk, Draws};
use store::{Store, CORRUPT, open_log, recover, put, get, len};

// The workload: three puts, key 1, then 2, then 1 again, of the values 10, 20, 30.
const PUTS: usize = 3;

fn key(i: usize) -> u8 {
    (i % 2).wrap::<u8>() +% 1
}

fn value(i: usize) -> u8 {
    (i +% 1).wrap::<u8>() *% 10
}

// Whether `s` holds what the workload's first `len(s)` puts leave, and no more.
fn holds_prefix(s: &Store) -> Bool {
    let want = [0u8; 16];
    for i in 0..len(s) {
        want.set(key(i).wrap::<usize>(), value(i));
    };
    let same = len(s) <= PUTS;
    for w in &want, k in 0.. { if *w != get(s, k.wrap::<u8>()) { same = false } };
    same
}

// One boot with the store recovered: checks it against what was acknowledged, then makes the
// puts still to do, acknowledging each once `put` returns. -2 when the store lost an
// acknowledged put or holds one never made, -1 when the disk failed a put (no bug: the program
// stops there), else how many puts it holds.
fn work(s: &mut Store, log: &Writer, dir: &Dir, acked: &Atomic<Int>) -> Int with Fs {
    if len(s).wrap::<Int>() < acked.load(SeqCst) || !holds_prefix(s) {
        -2
    } else {
        let failed = false;
        let i = len(s);
        while !failed && i < PUTS {
            match put(s, log, dir, key(i), value(i)) {
                Ok(_) => {
                    i +%= 1;
                    acked.store(i.wrap::<Int>(), SeqCst)
                },
                Err(_) => failed = true,
            }
        };
        if failed { -1 } else { len(s).wrap::<Int>() }
    }
}

// One boot of the machine, the program from its start, on the directory `dir`: opens the log,
// recovers the store and works. -3 when recovery finds the store corrupt, -1 when the disk failed
// it.
pub fn boot(dir: &Dir, acked: &Atomic<Int>) -> Int with Fs, Alloc portable {
    event("boot");
    let Ok(log) = open_log(dir) else { return -1 };
    let r = match recover(dir) {
        Ok(s) => work(&mut s, &log, dir, acked),
        Err(e) if e.errno() == Some(CORRUPT) => -3,
        Err(_) => -1,
    };
    // The close's answer is not looked at: each put that answered `Ok` synced the log.
    let _ = log.close();
    r
}

// A boot on the simulated disk, in its root.
pub fn session(acked: &Atomic<Int>) -> Int with MemTree, Alloc portable {
    match root() {
        Ok(d) => boot(&d, acked),
        Err(_) => -1,
    }
}

// Every history of the disk with at most two rare arms: a crash after any op that changed the
// disk, what it left of each unsynced file, a failed, full or short read or write, a failed sync.
fn main() -> Int with Alloc, Loopback, Panic {
    let acked = atomic(0);
    let n = disk_world(Draws::Search(2), Disk { fail: 1, short: 1, full: 1, crash: 1 }, || {
        session(&acked)
    });
    if n == -2 { Panic.panic("the store lost a put it acknowledged, or holds one never made") };
    if n == -3 { Panic.panic("the store is corrupt: its index commits a record its log lost") };
    n
}
```

```text
outcome: value 3
trace: boot
```

`weir run` takes the first answer of every draw: no fault and no crash, three puts. `weir explore --stop-on-failure` searches the crashes and what each leaves, the paths with the fewest rare arms first:

```text explore --stop-on-failure
paths: 17 (stopped at failure), inconclusive: 0
coin: 15
rare arms: 1
  #15 crash: the machine crashed before sync at store.weir:74:5 in store::put ← work (main.weir:39:19) ← boot (main.weir:58:18) ← session (main.weir:70:18) ← closure (main.weir:80:9)
    lost: 2 bytes written at 0 to disk0/log
outcome: halt "the store is corrupt: its index commits a record its log lost" at 83:18
trace: boot, boot, fatal:the store is corrupt: its index commits a record its log lost
```

One rare arm: the machine crashed before `put`'s `log.sync()`, after the commit made the index durable. The crash lost the log's unsynced record (the common arm, which the line under it names: `disk0` is the world's directory), so the next boot read an index counting a record its log does not hold. The commit must come after the record is durable: with `commit` moved after `log.sync()`, `Search(2)` runs all 1010 histories, and every one keeps every acknowledged put (597 end with three puts, 413 with a put the disk failed, the program's `-1`). The directory sync in `commit` is needed too: without it, the rename that commits is a name change no sync made durable, a crash takes it back, and the search finds an acknowledged put lost, again with one rare arm, on path 17; its explanation lists what the crash took back: the creations of `log` and `index.tmp`, and the rename of `index.tmp` to `index`. `weir run --coins <path> --explain-path`, and the native binary run with `WEIR_RT='--report --coins <path>'`, replay a found path exactly, as in lesson 25.

A seed sweep finds it by chance. `examples/kvstore/sweep.weir` runs the same workload under the 50 seeds from 101 on, each one history in which every op fails, comes up short or crashes the machine once in a hundred: one of them breaks the store, seed 116. Built natively, 2000 seeds run in under a tenth of a second and break it 72 times. Which seeds break, and how many, moves whenever the model's draws change; the search needed no seed range, reports a failure with the fewest rare arms, and its explanation names the crash and what it took back.
A seed sweep finds it by chance. `examples/kvstore/sweep.weir` runs the same workload under 50 seeds, each one history in which every op fails, comes up short or crashes the machine once in a hundred: one of them breaks the store, seed 40. Built natively, 2000 seeds run in under a tenth of a second and break it 55 times. Which seeds break, and how many, moves whenever the model's draws change; the search needed no seed range, reports a failure with the fewest rare arms, and its explanation names the crash and what it took back.

The store never names the simulation, so the same `store.weir` runs on the real file system: `examples/kvstore/threads.weir` boots it under `std::fs::Blocking` in the directory it runs in, `io_uring.weir` under `Evented` (io_uring or epoll). A first run makes the three puts, a second recovers them; `weir build -O examples/kvstore/threads.weir -o kv && WEIR_RT=--report ./kv` prints `outcome: value 3` both times.

**Every cut, with nothing drawn.** A store whose run is short needs no search. `std::sim::every_cut(make, run, check)` calls `run` once for each file operation it makes and cuts the power at that one, and calls `check` for each state the disk may then be in: every name and every write that no sync made durable lost, kept or torn. `weir test` runs it. The log below keeps a checksum beside each number, since a torn record looks like any other; `told` stands outside the disk, as `acked` did.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::hash::{crc32};
use std::memfs::{MemFs};
use std::sim::{every_cut};
use std::test::{assert};
use std::wire::{Cursor, put_u32_le};

// A log of numbers: four bytes each, then their CRC-32, so that a half-written one shows.
fn read(dir: &Dir) -> Result<Buf<u32>, ErrorKind> with Alloc, Fs local {
    let all: Buf<u32> = Buf::new();
    let text = match dir.read_all(b"log") {
        Err(NotFound) => return Ok(all),
        r => r?,
    };
    let c = Cursor::new(&text);
    while let (Some(n), Some(sum)) = (c.get_u32_le(), c.get_u32_le()) {
        if sum != check(n) { break };
        all.push(n)
    };
    Ok(all)
}

fn check(n: u32) -> u32 {
    crc32(0, &n.to_le_bytes())
}

// Writes `n` as record `at`, over what a power cut left there. `Ok` once it is on the disk.
fn append(dir: &Dir, at: usize, n: u32) -> Result<Unit, ErrorKind> with Alloc, Fs local, Panic {
    let record: Buf<u8> = Buf::new();
    put_u32_le(&mut record, n);
    put_u32_le(&mut record, check(n));
    let log = dir.open_or_create(b"log")?;
    log.write_all_at(&record, at * 8)?;
    // The bytes, then the name of a new file.
    log.close()?;
    dir.sync()
}

const NUMBERS: [u32; 3] = [7, 8, 9];

#[test]
fn what_was_acknowledged_is_there_after_any_power_cut() with Alloc portable, Loopback, Panic {
    with MemFs(slots());
    let told = atomic(0usize);
    every_cut(
        // Before each run: the disk as it is to be found. Everything here is durable.
        |_dir| told.store(0, SeqCst),
        // The run that is cut: it notes what it was told, outside the disk.
        |dir| {
            for &n in &NUMBERS, at in 0.. {
                if append(dir, at, n).is_err() { return };
                told.store(at + 1, SeqCst)
            }
        },
        // The next start: what must hold of what is left.
        |dir, _done| {
            let all = read(dir).expect("the log opens");
            assert(told.load(SeqCst) <= all.len(), "a number was acknowledged and is lost");
            assert(NUMBERS.starts_with(&all), "the log holds something else")
        },
    )
}
```

```text test
test what_was_acknowledged_is_there_after_any_power_cut: ok
1 tests: 1 passed, 0 failed
```

Try it: delete `dir.sync()` from `append` and answer `log.close()`. The bytes of the first number are on the disk and the name `log` is not, and the test halts with `a number was acknowledged and is lost`. Delete the test of `sum` instead, and a torn record is read as a number: `the log holds something else`. Over the `store` above, run natively for its many outcomes, the same three closures find the commit that came before its record. What `every_cut` leaves to `disk_world` are operations that fail and a program that is started again after one.

**Three classic bugs.** A program that retries a failed `sync` has lost data: the failure left what it was to make durable readable but off the disk for good, and the retry succeeds without writing it (PostgreSQL met this in 2018 as "fsyncgate", and now treats a failed `fsync` as fatal). `tests/std/search_fsync_retry.weir` is such a log; the search finds the acknowledged record a crash then loses, with two rare arms, the failed sync and the crash, and `tests/std/search_failed_sync.weir` shows what reads see meanwhile. Writing a new file and renaming it over the old, the usual way to replace a file whole, is durable only once the directory is synced: `tests/std/search_dir_sync.weir` leaves that out, and one crash takes the rename back. A log that trusts a record because it looks whole needs a checksum, and must compare it: `tests/std/search_torn_record.weir` never does, and the search finds the crash that leaves a record's tag on the disk and zeros after it, the file as long as if the record were whole.

**A disk in a network.** `net_world`'s `Net` serves the simulated tree's files too. `disk_faults(disk, || …)` makes the file ops of its body fail, come up short and doom failed syncs as `disk_world`'s do, drawn from the world's draws as the network's faults are, and `disk_root()` opens the tree's root; a function that performs both `Net` and `Fs` names each capability (`with net: Net, disk: Fs`) and performs the op through it, turning the errno into a kind itself (`kinded(disk.open_errno(…))`, `error::kinded`), as the server of `tests/std/search_net_disk.weir` does. A node's crash (lesson 25's `crash_point` and `node`) settles its own page cache where it happens: each write and name change its process made and no sync made durable is left lost, torn or kept before the node's guards close its files, and another node's are untouched, as one process's crash leaves another's page cache alone. A `sync` can fail too (`Network { fail, … }`): it fails when it completes, after the tasks that ran while it was in flight, with what it was to make durable doomed, so a server that answers before its data is durable, then treats the failure as fatal and crashes, is caught with the answer already sent. `tests/std/search_node_disk.weir` is a log server that acknowledges a byte before syncing it, and `Search(1)` finds the history in which its crash loses an acknowledged byte.

**What the simulated disk leaves out.** A search that passes says the store survives the faults the model draws, not every fault a disk has:

- one disk for the whole tree: the nodes of a `net_world` share it, each process with a page cache of its own, so two nodes writing one file is outside the model;
- tears only at a write's half (its first half, its second, or its first with the file at full length), and only of each file's last unsynced write: no other subset of sectors, no older write torn;
- zeros, never another file's stale blocks, in the part of a torn write that did not reach the disk;
- one order for names: a directory sync makes its own changes durable with those they depend on, not ext4's ordered journal or any other file system's metadata order;
- after a failed sync, bytes doomed one by one, where Linux dooms whole pages a later write can rescue;
- no latent sector errors, bit rot or misdirected writes: a read returns what is on the disk or fails `InputOutputError` whole;
- `StorageFull` only as a drawn fault, never from the disk filling up.

## 27. Durable functions

A checkout reserves the goods, charges the card and ships the order. If the machine dies after the charge and before the shipment, the next run must ship without charging again. Durable-execution engines (Temporal, Restate, DBOS) do this by journaling the result of each side effect and, after a crash, replaying the workflow from its start, answering each side effect from the journal. It is correct only if the code between two side effects takes the same path again, so those engines ask their users never to read the clock, draw a random number or touch a file outside a side effect, and catch a broken promise at run time, if at all.

`checkout` below says `with Shop, Backoff`. It cannot read the clock, draw randomness or touch files directly, and `Backoff`'s one operation waits and answers nothing, so the workflow learns nothing from waiting. Give this function the same order and the same answers and it takes the same path. The row rules out those sources of variation, not all of them: a workflow should not, for example, branch on an atomic another task can change.

A payment service may also fail for a reason that passes: it could not be reached. `charge` says so in its answer type, `Result<Int, Retry<ErrorKind>>` (`std::durable::Retry`), and `checkout` tries it up to three times, waiting 100 ns and then 200 ns between tries.

```weir checkout.weir
// A checkout workflow (tutorial lesson 27): reserve the item, charge the card, ship the order.
// `checkout`'s row names `Shop` and `Backoff` and nothing else, so everything it sees between two
// ops is a `Shop` answer: no clock, no random number, no file. That is what lets
// `std::durable::Durable` replay it after a crash from the answers its journal holds
// (`threads.weir` on real files, `search.weir` and `keyed.weir` on a simulated disk that crashes,
// `world.weir`'s test with a payment service that refuses twice and a power cut between tries).
use std::durable::{Retry};
use std::error::{ErrorKind};

// The shop's side effects. Each is `once`: its handler may suspend on I/O, and a journaled op's
// answer comes from the disk.
pub effect Shop default portable migrates cross {
    // Holds the goods of `order`: a reservation number.
    once fn reserve(order: Int) -> Int;
    // Charges `cents` to `card`: a receipt number, or a `Retry` when the payment service could not
    // be reached, which settles no step: the charge runs again, and a replay answers it again.
    once fn charge(card: Int, cents: Int) -> Result<Int, Retry<ErrorKind>>;
    // Ships what `reservation` holds, paid by `receipt`.
    once fn ship(reservation: Int, receipt: Int);
}

// Waits `d` nanoseconds before the workflow tries again. It answers nothing, so the workflow
// learns nothing from waiting, and it is no op of `Shop`: nothing journals it.
pub effect Backoff default portable migrates cross {
    once fn wait(d: Int);
}

// The workflow: its receipt, or -1 when three tries could not reach the payment service. Run
// it again later and it charges where it stopped: refused tries alone settle no step.
pub fn checkout(order: Int) -> Int with Shop, Backoff {
    let held = reserve(order);
    let Some(receipt) = charged(4242, 1999) else { return -1 };
    ship(held, receipt);
    receipt
}

// The card charged in at most three tries, 100 ns and then 200 ns apart. A refused try is the
// journal's same step, so the service sees each try under one key; once one is refused, nothing
// but the same charge may follow it, which the loop keeps to.
fn charged(card: Int, cents: Int) -> Option<Int> with Shop, Backoff {
    let pause = 100;
    for tries in 1..4 {
        if let Ok(receipt) = charge(card, cents) { return Some(receipt) };
        if tries < 3 {
            wait(pause);
            pause *%= 2
        }
    };
    None
}
```

### A handler for any effect

Journaling `Shop` by hand is a handler with one clause per operation, each doing the same thing: look in the journal, else perform the operation and record its answer. An *effect-generic handler* writes that once. `handler H<E: effect>` takes the effect as a parameter; its one clause, `_`, stands for every operation of `E`: `op` says which (`op.name`; its type `Op` comes from `std::effect`), `args` is its arguments (one value, or a tuple), `R` its result, and `forward(args)` performs it at the next handler of `E` out. `with H::<Shop>;` installs it for `Shop`:

```weir
use std::effect::{Op};
use checkout::{Backoff, Shop, checkout};

handler Traced<E: effect>: shared for E with E {
    fn _<A, R>(op: Op, args: A) -> R {
        event(op.name);
        forward(args)
    }
}

handler Fixed: shared for Shop {
    tail fn reserve(_) {
        500
    }
    tail fn charge(_card, _cents) {
        Ok(1000)
    }
    tail fn ship(_reservation, _receipt) {
        event("shipped")
    }
}

handler NoWait: shared for Backoff {
    tail fn wait(_d) {}
}

fn main() -> Int {
    with NoWait;
    with Fixed;
    with Traced::<Shop>;
    checkout(17)
}
```

```text
outcome: value 1000
trace: reserve, charge, ship, shipped
```

The clause is checked once, as a generic function, for every effect it will ever serve; for `Traced::<Shop>` the compiler writes one handler of `Shop` that calls it per operation (`weir elaborate` shows it). An effect-generic handler holds no state of its own: what it needs, it asks of another effect in its row.

### `std::durable`

`std::durable::Durable<E>` is such a handler. Its clause encodes the arguments (`std::codec`), asks its `Journal` for the next record, and answers from it when it holds one; otherwise it forwards the operation and returns the answer, journaling it first unless it holds a `Retry`, which it keeps for the step's record instead. `open_journal` opens the file named by a `Workflow`, writes its header when the file is new (the format, its version and the workflow's ID, so that a journal renamed to another workflow's name is refused), reads every record back once to check it, and syncs the directory: the first version of this lesson's journal did not, and the search found the crash that took the whole journal back with the file's creation. `JournalFile(&f)` writes and syncs each record, its step and a CRC-32C in it, before the answer reaches `checkout`, so a crash damages at most the last record, which the next run reads as absent and overwrites; a damaged record with whole records after it is an error `open_journal` answers, never a silent loss of the steps after it. A record of another operation, or of the same one with other arguments, halts the run: the code or input changed under its journal.

A refused charge settles nothing: the journal stays at the charge's step, and the next try is that step again, under the same key, whether it comes after a wait in this run or in the next run, after a crash. When the charge is taken, its record holds the refused answers ahead of the receipt, written and synced once, and a replay answers them in order, one per try, then the receipt: a workflow that counts its tries, or reads the error, takes the same path as the run that journaled the charge, and a later operation carrying that count matches its record. One rule keeps the journal a replay: after an unsettled answer the next operation must be the same one with the same arguments, or the run must end, and `JournalFile` halts any other before it runs. A crash between tries loses the refusals no record holds yet, so the next run's tries are its own; the rule is why that is safe, since no operation after them was journaled and nothing in the journal depends on them. The refused answers of one step count toward its record's 16 MiB, past which `JournalFile` halts, so a retry loop must be bounded. A workflow that turns to another payment service after a failure needs that failure settled, an ordinary `Err`, so that the journal holds the choice.

The test runs the workflow on lesson 26's disk, which crashes after any operation that changed it. The payment service lives outside the machine, as a real one does, and counts what it did in atomics that `main` reads after the world ends. `Waits` answers `Backoff` in simulated time, and gives the search two more places to cut the power, as a wait begins and as it ends; `boot` boots the machine again after a cut:

```weir world.weir
use std::memfs::{MemTree, root};
use std::durable::{Durable, Journal, JournalFile, Key, Retry, Workflow, open_journal};
use std::error::{ConnectionRefused};
use std::rand::{Draw};
use checkout::{Backoff, Shop, checkout};

// What the outside world saw: charges made, orders shipped, the keys already served, how many
// more tries at a charge the payment service refuses, unreached, and the simulated nanoseconds
// the machine has waited between tries.
pub struct Ledger {
    pub charges: Atomic<Int>,
    pub shipped: Atomic<Int>,
    pub seen: Atomic<Int>,
    pub refusals: Atomic<Int>,
    pub waited: Atomic<Int>,
}

pub fn ledger() -> Ledger {
    Ledger {
        charges: atomic(0),
        shipped: atomic(0),
        seen: atomic(0),
        refusals: atomic(0),
        waited: atomic(0),
    }
}

// The service asks the same journal as Durable, including on a retry after a crash.
handler Services(l: &Ledger, keyed: Bool): shared for Shop with Journal {
    tail fn reserve(order) {
        500 +% order
    }
    tail fn charge(_card, _cents) {
        let k = Journal.key();
        if self.l.refusals.load(SeqCst) > 0 {
            // Unreached: nothing charged, and an answer that settles no step.
            let _ = self.l.refusals.fetch_sub(1, SeqCst);
            Err(Retry { error: ConnectionRefused })
        } else {
            if !served(self.l, k, self.keyed) {
                let _ = self.l.charges.fetch_add(1, SeqCst);
            };
            Ok(1000 +% slot(k))
        }
    }
    tail fn ship(_reservation, _receipt) {
        let k = Journal.key();
        if !served(self.l, k, self.keyed) {
            let _ = self.l.shipped.fetch_add(1, SeqCst);
        };
    }
}

// Three operations per order, enough bits for the demo's two orders, 17 and 18.
fn slot(k: Key) -> Int {
    (k.workflow.id.wrap::<Int>() -% 17) *% 3 +% k.step
}

fn served(l: &Ledger, k: Key, keyed: Bool) -> Bool {
    let bit = 1;
    for _ in 0..slot(k) { bit *%= 2 };
    let before = l.seen.fetch_or(bit, SeqCst);
    keyed && before & bit != 0
}

// What a boot answers when the power was cut.
const CUT: Int = -2;

// The waits between tries, in simulated time: a wait moves `waited` on and returns. The power
// may be cut as a wait begins or as it ends, each a rare arm of the search: the cut loses the
// boot and the refused answers no record holds yet, and the next boot's tries are its own.
handler Waits(l: &Ledger): shared for Backoff -> Int with Draw {
    fn wait(d) cont k {
        if Draw.fault(1) {
            cancel k;
            CUT
        } else {
            let _ = self.l.waited.fetch_add(d, SeqCst);
            if Draw.fault(1) {
                cancel k;
                CUT
            } else {
                resume k(())
            }
        }
    }
}

// The machine, booted until a boot is not cut: the workflow from its start, resumed from its
// journal.
pub fn boot(l: &Ledger, keyed: Bool) -> Int with
    MemTree,
    Draw portable,
    Alloc {alloc: tail} portable,
    Panic portable,
{
    event("boot");
    let r = run_order(17, l, keyed);
    while r == CUT {
        event("boot");
        r = run_order(17, l, keyed)
    };
    r
}

fn run_order(order: Int, l: &Ledger, keyed: Bool) -> Int with
    MemTree,
    Draw portable,
    Alloc {alloc: tail} portable,
    Panic portable,
{
    let Ok(d) = root() else { return -1 };
    let Ok(f) = open_journal(&d, Workflow { id: order.wrap::<u64>() }) else { return -1 };
    let r = {
        with Waits(l);
        with JournalFile(&f);
        with Services(l, keyed);
        with Durable::<Shop>;
        checkout(order)
    };
    // Each record was synced as it was written: the close has nothing to add.
    let _ = f.close();
    r
}
```

```weir
// `checkout` made durable, on a disk that crashes after any op that changed it and keeps, loses
// or tears what was not synced. `weir explore --stop-on-failure` searches every such history with
// at most two rare arms and finds the one that charges the card twice: the machine crashes after
// the charge, before its answer is journaled, so the next boot charges again. An op in flight at a
// crash runs again; only a service that honours its idempotency key makes it once (`keyed.weir`).
use std::sim::{disk_world, Disk, Draws};
use world::{ledger, boot};

fn main() -> Int with Alloc, Loopback, Panic {
    let l = ledger();
    let r = disk_world(Draws::Search(2), Disk { fail: 0, short: 1, full: 0, crash: 1 }, || {
        boot(&l, false)
    });
    if l.charges.load(SeqCst) != 1 { Panic.panic("the card was charged twice") };
    if l.shipped.load(SeqCst) < 1 { Panic.panic("the order was never shipped") };
    r
}
```

```text
outcome: value 1001
trace: boot
```

`weir run` takes the common answer of every draw: no crash. The search:

```text explore --stop-on-failure
paths: 9 (stopped at failure), inconclusive: 0
coin: 7
rare arms: 1
  #7 crash: the machine crashed before write_at
outcome: halt "the card was charged twice" at 14:38
trace: boot, boot, fatal:the card was charged twice
```

```text coins 7
outcome: halt "the card was charged twice" at 14:38
trace: boot, boot, fatal:the card was charged twice
```

One rare arm: the machine crashed after the charge, before the charge's record was written (the journal held its header and the reservation's record, both synced). The next boot replayed the reservation from the journal, found no record for the charge, and charged again. No journal can prevent this: the next run cannot know whether the operation in flight at the crash happened.

What a journal can give is a name for it. `Journal.key()` pairs the workflow ID with the operation's zero-based step. The charge is step 1 for **every** order, so a service must use both parts. Pick an ID unique among workflows using the service and keep it through restarts. Here each order is one workflow. A payment service remembers the result under the key and answers a repeated key without acting again. `keyed.weir` is the same test with services that honour their keys:

```weir
// `search.weir` with services that honour their idempotency keys: `weir explore` runs every
// history with at most two rare arms (crashes, torn and lost writes, short reads and writes) and
// in each the card is charged once and the order shipped once.
use std::sim::{disk_world, Disk, Draws};
use world::{ledger, boot};

fn main() -> Int with Alloc, Loopback, Panic {
    let l = ledger();
    let r = disk_world(Draws::Search(2), Disk { fail: 0, short: 1, full: 0, crash: 1 }, || {
        boot(&l, true)
    });
    if l.charges.load(SeqCst) != 1 { Panic.panic("the card was charged twice") };
    if l.shipped.load(SeqCst) != 1 { Panic.panic("the order was shipped twice, or never") };
    r
}
```

```text explore
paths: 308 (all), inconclusive: 0
outcome: every path ends in an outcome
  value 1001: 308 paths
```

With a payment service that refuses the first two tries, the search also cuts the power as a wait begins or ends. The refusals are the outside world's, kept in the ledger across boots, so a boot after a cut meets the second refusal, waits again and is charged on its third try overall, under the charge's key:

```weir
// `keyed.weir` with a payment service that refuses the first two tries at the charge. Each
// history may also cut the power as a wait between tries begins or ends: in each the card is
// charged once and the order shipped once.
use std::sim::{disk_world, Disk, Draws};
use world::{ledger, boot};

fn main() -> Int with Alloc, Loopback, Panic {
    let l = ledger();
    l.refusals.store(2, SeqCst);
    let r = disk_world(Draws::Search(2), Disk { fail: 0, short: 0, full: 0, crash: 1 }, || {
        boot(&l, true)
    });
    if l.charges.load(SeqCst) != 1 { Panic.panic("the card was charged twice, or never") };
    if l.shipped.load(SeqCst) != 1 { Panic.panic("the order was shipped twice, or never") };
    r
}
```

```text explore
paths: 255 (all), inconclusive: 0
paths: 182 (all), inconclusive: 0
outcome: every path ends in an outcome
  value 1001: 255 paths
  value 1001: 182 paths
```

`examples/durable/threads.weir` runs the same `checkout` on real files: `weir build examples/durable/threads.weir -o checkout`, then `./checkout crash` (the process dies as the order ships) and `./checkout` (it ships, and the card is charged once). Kill it with `kill -9` anywhere instead and the same holds for every operation whose record reached the disk.

**Limits** (docs/research/durable.md §4): an operation's parameters must be owned values, so `Fs` and `Net`, whose operations take borrows, cannot be journaled directly. Nothing checks that a `with Durable::<E>` body reaches no effect but `E`. There is no journal migration, and a journal of an older format is refused: run the same code and inputs, one run at a time, against the same directory. A journal cut exactly at a record boundary cannot be told from a shorter one, and the steps after the cut run again.

## 28. Writing a library

A library is a package other packages depend on, so its `pub` items are a promise: their signatures, their doc comments and their committed `.iface` entries are what its users build against. This lesson writes one, a small least-recently-used cache, in package `cache`: `cache/weir.pkg` says `package cache`, `cache/lru.weir` is the library and `cache/tests.weir` its tests.

The cache is generic over its key and value types. `Weigh` is the library's own trait, which a user implements for the values it caches. Each impl block declares the bounds its methods need, and no more: `len` needs nothing, `get` compares keys (`K: Eq`) and copies one in (`copy`), and `new`, `put` and `trim_to` store and drop values, so the cache must own them (`owned`) and destroying one may free memory (`drops {Alloc}`, lesson 16). `get` hands out a borrow of a value, `Option<&{self} V>`: the result borrows the cache, not `k`. The iterator `Keys` borrows the cache too, and its `next` reads through the free function `key_at`, as `std::map`'s iterators do. `///` comments document each `pub` item and `//!` the module; ``[`Lru::trim_to`]`` links to the method.

```weir lru.weir
//! A least-recently-used cache, [`Lru`]: it holds a fixed number of entries and, when full,
//! evicts the one used least recently to make room.
use std::buf::{Buf};
use std::cmp::{Eq};
use std::iter::{Iterator};

/// What keeping a value costs, for [`Lru::trim_to`]. Implement it for your value type.
pub trait Weigh {
    /// The cost of keeping `self`, in units of your choosing.
    fn weight(&self) -> usize;
}

// One entry: its key, its value, and the tick it was last used at.
struct Slot<K, V> {
    key: K,
    val: V,
    used: u64,
}

/// A cache from `K` to `V` holding at most `cap` entries.
pub struct Lru<K, V> {
    slots: Buf<Slot<K, V>>,
    cap: usize,
    tick: u64,
}

impl<K, V> Lru<K, V> {
    /// The number of entries.
    pub fn len(&self) -> usize {
        self.slots.len()
    }
}

impl<K: Eq + copy, V> Lru<K, V> {
    /// The value for `k`, marked most recently used; `None` on a miss.
    pub fn get(&mut self, k: K) -> Option<&{self} V> {
        let hit = |s: &Slot<K, V>| s.key == k;
        let i = self.slots.position(hit)?;
        self.tick +%= 1;
        let s = &mut self.slots[i];
        s.used = self.tick;
        Some(&s.val)
    }
}

impl<K: Eq + copy + owned, V: owned + drops {Alloc}> Lru<K, V> {
    /// An empty cache that holds at most `cap` entries, at least one.
    pub fn new(cap: usize) -> Lru<K, V> with Alloc {
        let cap = if cap == 0 { 1 } else { cap };
        Lru { slots: Buf::with_capacity(cap), cap, tick: 0 }
    }

    /// Maps `k` to `v`, marked most recently used. When `k` is new and the cache is full, the
    /// entry used least recently makes room.
    pub fn put(&mut self, k: K, v: V) with Alloc {
        self.tick +%= 1;
        let fresh = Slot { key: k, val: v, used: self.tick };
        let at = match self.slots.position(|s| s.key == k) {
            Some(i) => Some(i),
            None => if self.slots.len() >= self.cap { oldest(&*self) } else { None },
        };
        match at {
            Some(i) => if i < self.slots.len() {
                self.slots[i] = fresh;
            } else {
                self.slots.push(fresh);
            },
            None => self.slots.push(fresh),
        }
    }
}

impl<K: Eq + copy + owned, V: owned + drops {Alloc} + Weigh> Lru<K, V> {
    /// Evicts the entries used least recently until the values weigh at most `budget` in all;
    /// returns how many it evicted.
    pub fn trim_to(&mut self, budget: usize) -> usize with Alloc {
        let evicted = 0usize;
        while weight(&*self) > budget {
            let Some(i) = oldest(&*self) else { break };
            if i < self.slots.len() {
                self.slots.swap_remove(i);
                evicted +%= 1;
            } else {
                break
            }
        };
        evicted
    }
}

// What the values weigh in all, saturating.
fn weight<K, V: Weigh>(c: &Lru<K, V>) -> usize {
    let total = 0usize;
    for s in &c.slots {
        total +|= s.val.weight();
    };
    total
}

// The slot used least recently.
fn oldest<K, V>(c: &Lru<K, V>) -> Option<usize> {
    let best: Option<usize> = None;
    for s in &c.slots, i in 0.. {
        best = match best {
            Some(b) => if b < c.slots.len() && c.slots[b].used <= s.used {
                Some(b)
            } else {
                Some(i)
            },
            None => Some(i),
        };
    };
    best
}

impl<K: copy, V> Lru<K, V> {
    /// The keys, in the order their entries were made. The iterator borrows the cache.
    pub fn keys(&self) -> Keys<K, V> {
        Keys { c: self, at: 0 }
    }
}

/// The iterator [`Lru::keys`] returns.
pub struct Keys<K, V>: forget {
    c: &Lru<K, V>,
    at: usize,
}

impl<K: copy, V> Iterator for Keys<K, V> {
    type Item = K;

    fn next(&mut self) -> Option<K> {
        let i = self.at;
        self.at = i +% 1;
        key_at(self.c, i)
    }
}

// The key of slot `i`.
fn key_at<K: copy, V>(c: &Lru<K, V>, i: usize) -> Option<K> {
    if i < c.slots.len() { Some(c.slots[i].key) } else { None }
}
```

The tests are a module of the package: save the next block as `tests.weir` beside `lru.weir`. It has no `main`, so `weir run` refuses it and `weir test tests.weir` is what runs it. A `#[test]` is a root, like `main`, and a test's private helper type (`Blob` below) stays out of the library's interface and its reference. `weir test tests.weir` runs the tests of `tests.weir` and of the modules of its package it loads, and `weir test` in `cache/` runs every module's, named by path (`test cache::tests::trims_by_weight: ok`). A package that depends on `cache` never runs them: `weir test` runs the tests of its own package alone.

```weir
use std::test::{assert, assert_eq};
use lru::{Lru, Weigh};

struct Blob: copy {
    size: usize,
}

impl Weigh for Blob {
    fn weight(&self) -> usize {
        self.size
    }
}

#[test]
fn evicts_the_least_recent() with Alloc, Panic {
    let c: Lru<Int, Int> = Lru::new(2);
    c.put(1, 10);
    c.put(2, 20);
    assert(c.get(1).is_some(), "1 is cached");
    c.put(3, 30);
    assert(c.get(2).is_none(), "2 was used least recently");
    assert_eq(c.keys().count(), 2);
}

#[test]
fn trims_by_weight() with Alloc, Panic {
    let c: Lru<Int, Blob> = Lru::new(4);
    c.put(1, Blob { size: 5 });
    c.put(2, Blob { size: 7 });
    c.put(3, Blob { size: 1 });
    assert_eq(c.trim_to(8), 1);
    assert(c.get(1).is_none(), "1 went first");
}
```

```text test
test evicts_the_least_recent: ok
test trims_by_weight: ok
2 tests: 2 passed, 0 failed
```

In the package, `weir interface --bless lru.weir` writes `lru.iface`: a three-line `#` header saying what the file is, then one entry per `pub fn`. Commit it with the code, and review its diff as you review the code's: a line that appears there (`aborts: Panic.panic`, `may diverge`, `destroys values of V`) is something every caller now has to allow. `weir doc --out ref` writes the reference from the doc comments and the committed entries, and std's reference beside it in `ref/std`, which links such as ``[`Buf`]`` reach: `wrote 11 files to ref, and std's reference to ref/std`.

A second package, `app`, uses the cache through a path dependency:

```
package app
dep cache path ../cache with { Alloc, std::cmp::Eq }
```

```
use cache::lru::{Lru, Weigh};

struct Page: copy {
    bytes: usize,
}

impl Weigh for Page {
    fn weight(&self) -> usize {
        self.bytes
    }
}

fn main() -> Int with Alloc {
    let pages: Lru<Int, Page> = Lru::new(3);
    pages.put(1, Page { bytes: 400 });
    pages.put(2, Page { bytes: 300 });
    pages.put(3, Page { bytes: 200 });
    pages.get(1);
    pages.put(4, Page { bytes: 100 });
    pages.trim_to(600);
    pages.keys().fold(0, |acc, k| { *acc = *acc *% 10 +% k })
}
```

`weir run main.weir` in `app/` prints `outcome: value 14`: putting 4 evicts 2, used least recently, and trimming to 600 bytes evicts 3. The ceiling lists `std::cmp::Eq` because a trait bound is an effect a function takes: with `with { Alloc }` alone, each of `get`, `new`, `put` and `trim_to` is an error, such as ``error[R-Ceiling]: `cache::lru::Lru::get` takes `std::cmp::Eq`, outside the ceiling `with { Alloc }` that `weir.pkg` gives dependency `cache` `` (at `../cache/lru.weir:36:54`). `Weigh` needs no place in it: the dependency declares it, and you choose its impls. Write the trait by its path; a bare `Eq` names no prelude effect and is S-Name at the `dep` line.

A path dependency is read as it is on disk, and `weir fetch` neither pins nor hashes it. To publish the cache, commit it to a git repository and depend on one commit, `dep cache git <url> rev <commit> with { Alloc, std::cmp::Eq }`; `weir fetch` clones it and pins its hash in `weir.lock` (lesson 18). Upgrading is editing the `rev`. Suppose the next commit makes `new` refuse a capacity of 0 with `Panic` instead of taking it as 1. After `weir fetch`, `app` no longer checks: `new` takes `Panic`, outside its ceiling, and the error names the function. Before you widen the ceiling, read the diff of `lru.iface` between the two commits: the entry of `new` gains `aborts: Panic.panic`, and that line is the whole change you are agreeing to.

**Where to go next.** `docs/coming-from-rust.md` if Rust is your reference point; `examples/tour.weir`, `examples/stream.weir` (a streaming pipeline built from handlers) and `examples/kvd.weir` (a two-worker cache server whose table, behind a `Mutex`, holds three entries that own their value bytes, evicting the least recently used and freeing its bytes) in the repository; `examples/bugs/` lists thirteen bugs Weir rejects. `docs/surface.md` is the surface language's reference; `docs/design.md` explains why the language is built this way. On the command line, `weir lsp` is a language server (diagnostics, hover, completion, go to definition; `editors/` holds the setup for Neovim, VS Code, Helix and Zed) and `weir fmt` the formatter.
