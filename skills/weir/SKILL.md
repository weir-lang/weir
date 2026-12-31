---
name: weir
description: >-
  Use this skill when writing, changing, reviewing, testing or debugging a program in the Weir
  programming language: any `.weir` file, a `weir.pkg` package, the commands `weir check`,
  `weir run`, `weir test`, `weir build` or `weir fmt`, or a diagnostic such as `error[R-Loan]`,
  `error[W-Type]` or `error[S-Cap]`, even when the user names only the file or pastes only the
  error. It holds the syntax, where std keeps things, what to do when the compiler refuses a
  program, and the procedure to follow. Load it before the first line: Weir is new, and guessing
  from similar languages fails. Not for river weirs, not for software that only has weir in its
  name, not for programs in any other language, and not for the Rust source of the Weir compiler.
license: MIT OR Apache-2.0
compatibility: Needs the `weir` binary; `weir build` also needs clang 23.1.
metadata:
  checked-with: weir 0.1.0
---

# Weir

- **Effects.** Allocating, panicking, printing, files, sockets, time, tasks and errors are effects. A function's *row*, after `with`, lists exactly those it performs. A *handler* answers an effect's operations. `main`'s row takes what the system provides; `with` installs the rest.
- **Ownership.** One owner, moves, `&` and `&mut` that exclude each other, no written lifetimes.
- **Facts.** `xs[i]` and `a + b` need `Panic` in the row only where no test, loop bound or pattern before them proves them.

## Procedure

1. List what the program must do: inputs, exact output, each error, the empty and extreme cases.
2. Read, before the first line, what governs the world the program touches.
   - Files, arguments, standard input: `weir doc std::fs`, then `std::env`, `std::io`; so too any module of the table below.
   - Sockets, tasks, threads or timers: [references/tasks-and-network.md](references/tasks-and-network.md).
   - Text to parse, a tree, a container of your own, an arena, an allocator: [references/memory.md](references/memory.md).
   - Tests of code that reads, writes, waits or connects: [references/testing.md](references/testing.md).
3. Choose the data as said below, then write the program.
4. `weir check --format short main.weir` (`--lib` with no `main`). Repair the first error of each kind, apply `help:` lines, check again.
5. If the message does not say what to write, look under "When stuck", then at the end of `weir explain R-Loan`.
6. Read the task again, sentence by sentence. Name the `#[test]` or the run that shows each, and write what is missing, the hostile case first: a number past the range, several mistakes in one input, no input, a line without end, a peer that stops reading. A test calls the function `main` calls, never a copy of its wiring, and compares the exit status too. `weir test main.weir`.
7. Run it as its user will, `weir run main.weir -- args < input`, and read every line of output and the exit status against the task. `weir run` limits steps and simulates the network: build a server or a long computation, `weir build -O main.weir -o main`.
8. `weir fmt --write main.weir`, then `weir check`: no warning is left. Report what you did not run.

Where the compiler and this page disagree, believe the compiler.

## Choose the data first

- **A struct with `&mut self` methods owns what it works on**: `tokens: Buf<Token>`, not a `&[Token]` or a `&[u8]` beside fields that grow. Each call on such a borrow is R-Loan or R-Escape.
- **Text** is taken apart by a function, `lex(text) -> Buf<Token>`, whose tokens may hold `text: &[u8]`. What the methods of the parser answer holds places and numbers: a tree is an `enum` of `Box` and `Buf`.
- **Names** met again and again are numbered by a map local to that function, `HashMap<&[u8], usize>`, or an `Interner` where later code asks for the name again.
- **What was seen** is a `HashSet`, which keeps the order of insertion: no `Buf` and `contains`.
- **Links** in a list or a graph are `Option<usize>` into one `Buf` that owns the nodes. `Panic` is right for that indexing in private code.
- **Errors** own nothing: an enum with positions.
- **What a handler or a task produced** leaves through a local declared outside its `with`: a `&mut` in the handler, an `Atomic`, `Mutex` or `Join` for a task. What the body itself made is the `with`'s value, `let n = with Pool(…) { … };`; under `Pool`, `Evented` and `MemFs` a value takes `Panic`, since a body that `stop()` cancelled has none.

## Syntax

`//>` lines are what `weir run` prints.

### Values, types, control flow

Any local can be assigned; there is no `mut` on one. A `match` arm ends in a comma, also after a block. `+ - *` trap on overflow in every build, `+%` wraps, `+|` clamps, `checked_add` answers an `Option`.

```weir
use std::buf::{Buf};
use std::debug::{Debug, DeriveDebug};
use std::map::{HashMap};
use std::string::{Display, Fmt, String, println};

// `copy`: copied at each use (an `enum` too). With no kind a value moves; its last owner drops it.
struct Span: copy {
    lo: usize = 0,
    hi: usize,
}

enum Node {
    Leaf(Int),
    Pair(Box<Node>, Box<Node>),
    Named { name: String, body: Box<Node> },
}

impl Debug for Span = DeriveDebug;

impl Span {
    // The caller proves `requires`, the body `ensures`; neither runs.
    fn len(self) -> usize requires self.lo <= self.hi ensures result <= self.hi {
        self.hi - self.lo
    }
}

impl Display for Node {
    fn fmt(&self) with Fmt {
        match self {
            Leaf(n) if *n < 0 => "?".fmt(),
            Leaf(n) => n.fmt(),
            Pair(a, b) => f"({**a} {**b})".fmt(),
            Named { name, .. } => name.fmt(),
        }
    }
}

// A callback is a type parameter; `F::E` is whatever it performs.
fn twice<F: Fn(Int) -> Int>(f: F, x: Int) -> Int with F::E {
    let y = f(x);
    f(y)
}

// `?` leaves with the `None` or `Err`; `??` gives an `Option`'s default, or a way out.
fn setting(line: &[u8]) -> Option<(&[u8], u64)> {
    let (key, value) = line.trim().split_once(b'=')?;
    let n = value.parse_u64().ok() ?? return None;
    Some((key, n))
}

// A word is looked up by its bytes; only a new one is made a `String`.
fn count(text: &[u8]) -> HashMap<String, usize> with Alloc, Panic {
    let seen: HashMap<String, usize> = HashMap::new();
    for word in text.split(b' ') {
        if word.is_empty() { continue };
        *seen.get_or_insert_view(word, |w| (String::from_utf8_lossy(w), 0)) += 1
    }
    seen
}

fn main() with Alloc, Panic, Stdout {
    let n = 1;
    while n < 5 { n += 1 }
    let s = Span { hi: n };
    s = Span { lo: 1, ..s };
    let len = if s.lo <= s.hi { s.len() } else { 0 };
    println(f"{s:?} {len:>3}|{1.5:.2}");
    println(f"{Pair(Box::new(Leaf(3)), Box::new(Leaf(-4)))}");
    let xs: Buf<Int> = Buf::from_slice(&[30, 10, 20]);
    xs.sort_by(|a, b| b < a);
    for x in &mut xs { *x += 1 }
    for &x in &xs, i in 0.. { if i is 0 | 2 { println(f"{i}: {x}") } }
    let big: Int = xs.iter().filter(|x| **x > 11).map(|x| twice(|y| y + 1, *x)).sum();
    println(f"{big}");
    let words = count(b"a b a");
    println(f"{words.get_view(b"a").copied() ?? 0} {setting(b"port=80").is_some()}")
}

//> Span { lo: 1, hi: 5 }   4|1.50
//> (3 ?)
//> 0: 31
//> 2: 11
//> 56
//> 2 true
//> outcome: value ()
//> trace:
```

Also: `const LIMITS: [u32; 2] = [2, 3];`, `loop { break v }`, `while let Some(x) = it.next()`, `let Some(x) = o else { return };`, `match &v[..] { [b'-', rest @ ..] => …, [b'0'..=b'9', ..] | b"x" => …, _ => … }`, `x is Some(b'0'..=b'9')`, `0 <= i < n`, `for i in (0..n).iter().rev()`, `for x in a, y in b` over two slices of one length, `&v[a..b]`, `trait Size { fn size(&self) -> usize; }`, `b'x'` a byte, `destroy x;` to end a value early. A literal may run over lines; no `\` joins them.

In a pattern `&` stands before a name or a variant, `Some(&x)`, `&Some(x)`: `for &x in &xs` and `|&x|` copy once, where `*x` would clutter the body. `is Some(2)` and `{:?}` want `.copied()` on an `Option<&Int>`. `for x in &c` is for std's collections; for a type of yours, or a map behind a `&`, `for x in c.iter()`.

`v[i]` copies a `copy` element, `&v[i]` borrows any; `v.as_slice().get(i)` answers an `Option<&T>` (of one element, no range), where a `Buf`'s own `get` wants a proof. A value leaves a box by `Box::into_inner(b)`, an `Option` field by `.take()`. A container is `impl<T: owned + drops {Alloc}> Stack<T> { … }`.

Conversions: `u64::from(x)` where every value fits, `u8::try_from(x)` an `Option`, `x.wrap::<Int>()` the low bits, `n.nearest::<f64>()`. `Int` is 64 bits, signed; `len()` is a `usize`.

Text: a literal is a `Str`, built text a `String`, from `String::from_str("…")` or `String::from_fmt(f"…")`. A part of either is bytes, `&[u8]`, through `s.as_bytes()`, with methods to split, trim and parse (no import). `&buf` passes a `Buf<u8>` as `&[u8]`. A width known at run time: `s.push_padded(&n, width, ' ')`.

### Effects, handlers, errors, cleanup

```weir
use std::buf::{Buf};
use std::result::{catch};
use std::string::{println};

// Operations. Each comes back (`tail`) unless its kind says otherwise: `fallible` may end the
// `with` block instead, `raise` always does.
effect Store {
    fn get(key: Str) -> Option<Int>;
    fallible fn put(key: Str, v: Int);
}

// Its state, `mut` where a clause writes it or through it; `-> Bool`, what `abort` gives the `with`
// block; the row its clauses perform.
handler Small(mut held: Buf<(Str, Int)>, cap: usize) for Store -> Bool with Alloc {
    fn get(key) {
        for (k, v) in &self.held { if *k == key { return Some(*v) } };
        None
    }
    fn put(key, v) {
        if self.held.len() == self.cap { abort(false) };
        self.held.push((key, v))
    }
}

fn double(key: Str) with Store, Throw<Str> {
    let v = get(key) ?? throw("no such key");
    put("double", v *| 2)
}

fn main() with Alloc, Stdout {
    let fits = with Small(Buf::new(), 2) {
        put("a", 21);
        println(f"{catch(|| double("a")):?} {catch(|| double("b")):?} {get("double"):?}");
        put("c", 1);
        true
    };
    println(f"{fits}")
}

//> Ok(()) Err("no such key") Some(42)
//> false
//> outcome: value ()
//> trace:
```

`with H(…);` lasts to the end of its block. A clause's value is the operation's answer. A handler that changes one operation and leaves the others to the one outside ends in `..name`: `handler Loud() for Store with outer: Store, Stdout { fn put(key, v) { println(key); outer.put(key, v) } ..outer }`.

`r?` returns the `Err` where the function's result is a `Result`, and throws it anywhere else, a `catch` closure included. There write the type: `let r: Result<Int, Error> = catch(|| …);`.

A boxed closure is `Box<dyn Fn(A) -> R>`, the only `dyn`: else an enum, a type parameter or an effect. Shared ownership is `rc(x)`, `arc(x)`; shared change is `atomic(x)` for an integer or `Bool`, else `mutex(x)` with `m.with_lock(|v| …)` and `Lock` in the row.

`use geometry::{area};` reads `geometry.weir`. A `pub fn` is checked against its signature alone, so its row may need more words: the message gives them.

### Files, errors, tests

```weir
use std::buf::{Buf};
use std::cmp::{DeriveEq, Eq};
use std::debug::{Debug, DeriveDebug};
use std::env::{args};
use std::error::{ErrorKind};
use std::fs::{Blocking, Dir, Fs, cwd};
use std::io::{BufWrite, StdoutWrite, Write, write_fmt};
use std::memfs::{MemFs, root};
use std::string::{Display, Fmt, eprintln};
use std::test::{assert_eq};

enum Error {
    // `?` wraps an `ErrorKind` in this variant by itself.
    from Unread(ErrorKind),
    NotNumber(usize),
}

impl Eq for Error = DeriveEq;

impl Debug for Error = DeriveDebug;

impl Display for Error {
    fn fmt(&self) with Fmt {
        match self {
            Unread(e) => e.fmt(),
            NotNumber(n) => f"line {n}: not a number".fmt(),
        }
    }
}

fn sum(dir: &Dir, path: &[u8]) -> Result<Int, Error> with Alloc, Fs, Panic {
    let text = dir.read_all(path)?;
    let total = 0;
    for line in text.lines(), n in 1.. {
        total += line.trim().parse_int().ok() ?? return Err(NotNumber(n))
    }
    Ok(total)
}

// All of the program but its handlers, so that a test runs what `main` runs.
fn run(dir: &Dir, paths: &[Buf<u8>]) -> ExitCode with Alloc, Fs local, Panic, Stderr, Write {
    if paths.is_empty() {
        eprintln("usage: sum FILE..");
        return ExitCode::from(2)
    };
    for path in paths {
        match sum(dir, path) {
            Ok(total) => if write_fmt(f"{path}: {total}\n").is_err() { return ExitCode::FAILURE },
            Err(e) => {
                eprintln(f"{path}: {e}");
                return ExitCode::FAILURE
            },
        }
    }
    ExitCode::SUCCESS
}

// `cwd()` reaches only what is beneath the directory the program runs in.
fn main() -> ExitCode with Alloc, Env, Panic, Stderr, Stdout, Sys {
    with Blocking;
    with StdoutWrite;
    run(&cwd().expect("no working directory"), &args())
}

#[test]
fn sums_files() with Alloc, Loopback, Panic, Stderr {
    with MemFs(slots());
    let dir = root().expect("a root");
    dir.write_all(b"a", b"40\n 1\n").expect("a written");
    let out: Buf<u8> = Buf::new();
    let code = with BufWrite(&mut out) { run(&dir, &[Buf::from_slice(b"a")]).code };
    assert_eq(code, 0);
    assert_eq(&out[..], b"a: 41\n");
    assert_eq(sum(&dir, b"b"), Err(Unread(NotFound)))
}

//> outcome: exit 2
//> trace: stderr:usage: sum FILE..
```

In a test:

- The row is `with Alloc, Panic` at least.
- `assert_eq(a, b)`, never `assert(a == b, …)`. It takes both and wants `Eq` and `Debug`; `assert_ok` and `expect` want `Debug` of the error, and `expect` one that owns nothing. A list is compared whole, `assert_eq(xs, Buf::from_slice(&[1, 2]))`.
- Bind what owns memory before you read a field: `let o = assert_ok(options(args)); assert_eq(o.top, 3)`.

## Where std keeps things

| Need | Item |
|---|---|
| collections | `std::buf::Buf`, `std::map::HashMap`, `std::btree::BTreeMap` (ordered), `std::set::HashSet`, `std::deque::Deque`, `std::heap::BinaryHeap`; `std::cmp::{min, max, Reverse}` |
| rows named by a number; each distinct value numbered once | `std::id::{Table, IdMap, BitSet, Interner}` |
| a graph's cycles, order, reach | `std::graph::Edges` |
| a value out of a field behind `&mut` | `std::default::take` |
| flags, `--help`, subcommands | a struct and a line for each option: `std::cli::{Args, DeriveArgs, Options, flag, opt, arg, from_env}`, its program in `weir doc std::cli`; a value of your own type, `FromArg` |
| stdin | `std::io::{read_line, read_line_within, read_to_end}` |
| bytes from a socket, a file or a test, by the line, by the count, to the end | a source is a closure, `\|b\| socket.recv(b, until)`, `\|b\| file.read_next(b, &mut at)`, `\|b\| read_slice(data, &mut at, b)`: `std::io::{ReadBuffer, read_exact, read_record, read_rest, copy}` |
| many small writes to a socket, to a file | `std::io::WriteBuffer`, `std::fs::BufferedWriter` |
| a file as text; one of a bounded size | `dir.read_to_string(p)`, `dir.read_all_within(p, max)` |
| a file too large to hold | `std::fs::LineBlocks` |
| a log several write; a file with permissions; one writer at a time | `dir.append(p)`, `dir.create_with(p, Create { permissions: Permissions::from_mode(0o600) })`, `std::filelock::lock(dir, p, Exclusive, until)` (a plain program: `with std::time::BlockingClock;`) |
| a tree walked, removed; a directory for the time of a function | `std::fs::Walk`, `dir.remove_dir_all(p)`, `std::tempdir::TempDir::new(dir)` |
| time | `std::time::{Clock, Duration, Instant, sleep}` |
| logging | `std::log::{Log, info, warn}`, answered by `ToStderr(Info)` or `Discard`; named values for a program to read, `info_with("served", &[field("status", n), text("path", p)])` |
| random | `std::rand::{Random, below}`, answered by `XoshiroRandom(Xoshiro::seed(1))` |
| formats | `std::json`, `std::toml`, `std::wire` (binary), `std::regex`, `std::hash` |
| tests | `std::test::{assert, assert_eq, assert_ok, assert_err, assert_some, expect_panic}`; arguments, `std::env::GivenEnv` |

## Looking things up

- std: `weir doc std::map` a module, `weir doc HashMap` a type and its methods, `weir doc HashMap::get_or_insert` one of them with its row and an example. `weir doc --search binary search` when you do not know the name.
- the language: `weir doc reference` lists its sections, `weir doc reference:6.2` prints one.

## What the compiler accepts and you should not write

- `+%` or `+|` only to silence R-OverflowFact: a total that wraps or sticks is a wrong answer. A count is `+=`, with `Panic` in the row; a sum over input is `checked_add`, and a message.
- `Panic` in a `pub` row only for `v[i]`: test the index, or give the helper that finds it `ensures`.
- A `Result` that private helpers only pass on by `?`: put `Throw<E>` in their rows and `catch` it once.
- A `String` built only to print or to look up: a report is an `impl Display`, and `m.get_view(bytes)` finds a `String` key. `StdoutWrite` and a socket send at each call: format many lines into one `Buf`, `with BufWrite(&mut out) { … }`, and send it once.
- `{e:?}` for a user: write `{e}`. A wrong argument is an error, never the default.
- Seconds or nanoseconds in an `Int`: `Instant`, `const IDLE: Duration = Duration::from_secs(5);`.

## When stuck

- **R-EntryFact or R-OverflowFact although you tested it.** Facts are kept for plain locals: `let n = self.left; if n == 0 { return }; self.left = n - 1`. They are lost out of a tuple, after `is_empty()` (compare `len()` or match `[first, ..]`), after `while n < len && p(xs[n]) { n += 1 }`, for a `Buf` that a call was given `&mut` (go through `buf.as_slice()`), and for a digit matched by a range (`c -% b'0'` is right there). Else use `Panic`.
- **R-Loan or R-Escape at `put(&mut self.a, &self.b)`.** `put` takes `&Buf<T>` or `&mut Buf<T>`, not a slice. If it does, some field is a borrow: own it.
- **R-Store or R-ShapeStable at a call given a borrow and an `&mut`.** The callee might keep the borrow: pass a place or a number, or return the result and store it in the caller.
- **Many errors around a type parameter `T`.** `T: owned + drops {Alloc}` on every `impl` and every helper.
- **R-Home, or no `Alloc` serving a region.** Name the region: references/memory.md.
- **R-Migrate.** Code that waits may go on in another thread, so what it holds is `portable`: `F: Fn(Int) -> Int + portable`, `T: portable`; a callback that waits itself is `f: fn(Int) -> Int portable with Net`.
- **R-Bound asking for `portable`.** A handler with a field it writes, such as `BufWrite`, is not. A function that uses files and starts no task says `Fs local` in its row. A handler around tasks holds an `&Atomic<Int>` and is `: shared for Hits`. Draw `Random` first, in `main`, and pass the result in: `let m = with OsRandom([0; 256], 0) { HashMap::new_randomized() };`.
- **R-HandOut or R-Canon.** A clause lent out its handler's state: return a copy. A closure lent out its argument, or may panic: write a `for` loop. In a hole a box is `{**b}`, an array `{&a[..]:?}`.
- **A third try at one error.** Show it alone in a few lines; change the data.
