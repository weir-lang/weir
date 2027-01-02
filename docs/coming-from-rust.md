# Coming from Rust

Weir reads like Rust, and most of what you know carries over: `struct`, `enum`, `match`, `impl`, traits, moves, `&` and `&mut`, `Option` and `Result`. This page lists where it differs, as of 0.1.0. Each example is a program that was run with `weir run`, or lines cut from one; the tutorial (`docs/tutorial.md`) has the lessons the points name.

## Everyday syntax

**Locals need no `mut`.** Every local may be assigned; `let mut n` is a parse error that says so. Handler fields are the exception: one a clause writes is declared `mut` (lesson 4).

**Unused code is a warning, as in Rust.** A binder nothing reads (`unused_variables`), an import nothing names (`unused_imports`), a handler field declared `mut` that no clause writes (`unused_mut`) and a private item nothing reaches (`dead_code`) are `S-UnusedVar`, `S-UnusedImport`, `S-UnusedMut` and `S-UnusedItem`: the program still runs. `_x` silences the first, as in Rust; there is no `#[allow(…)]`, and an unused effect in a row is no warning but the error R-UnusedCap. A `with H` around a callback's call that never reaches `H` is `S-UnusedHandler`, which Rust has no word for.

```weir
fn main() -> Int {
    let n = 1;
    n +%= 41;
    n
}
```

**Some names are spelled otherwise.** An unknown type that is Rust's name for one of these, or differs from a built-in or declared type by case alone (`int`, `Usize`, `point`), is ``error[W-Name]: unknown type `bool`; did you mean `Bool`?``.

| Rust | Weir |
|---|---|
| `bool` | `Bool` |
| `&str` | `Str`, a string literal's type, `copy`; `&Str` is a borrow of one; text made at run time is a `&String` or a `&[u8]` view |
| `&[&str]` | `&[Str]` |
| `println!("x = {}", x)` | `println(f"x = {x}")`, with `use std::string::{println};` and `Stdout` in the row |
| `String` | `std::string::String` (`use std::string::{String};`); `string` is suggested `String` |
| `Vec<T>` | `std::buf::Buf<T>` (`use std::buf::{Buf};`) |
| `VecDeque<T>` | `std::deque::Deque<T>` (`use std::deque::{Deque};`) |
| `s.to_vec()`, `Vec::from(s)` | `Buf::from_slice(&v[..])` for `copy` elements, a byte view's among them |
| `type Id = u64;` | no type aliases: write the type, or a newtype `struct Id(pub u64): copy;`, which costs nothing natively; `type` at an item is a parse error |
| `trait IoLog = Io + Log;` | for a function's effects, a named row: `row IoLog = Io, Log;`, then `fn f() with IoLog` |
| `#[derive(Clone, Copy)] struct Meters(pub f64);` | `struct Meters(pub f64): copy;`: `copy` is `Clone` too; a tuple struct's kinds follow its fields; built `Meters(1.5)`, read `m.0`, matched `Meters(x)`, and `Meters` alone is a function value, as in Rust |
| `rng.f64()`, `fn u64(…)` | `next_f64()`, `next_u64(…)`: a built-in type's name cannot name a function (`S-Name`) |
| `struct Marker;` | `struct Marker {}`: a struct with no fields keeps its braces |
| `lo <= x && x < hi`, `(lo..hi).contains(&x)` | `lo <= x < hi`, `x in lo..hi`; include the upper end with `..=` |
| `matches!(e, P \| Q)` | `e is P \| Q`, an operator of a comparison's precedence; `P` binds nothing, and there is no guard: `e is P && c` |
| `for (x, y) in a.iter().zip(b)` | `for x in a, y in b` on slices of equal length; keep `zip` to stop at the shorter input |

**Compound assignment follows the operator.** `+=`, `-=`, `*=`, `/=`, `%=`, `&=`, `|=`, `^=`, `<<=` and `>>=` exist as in Rust, each computing `x = x op e` with `e` evaluated before the place, as Rust does on primitives, so the arithmetic ones trap as their operator does (see Numbers). The wrapping and saturating operators have their compound forms too, `+%=`, `-%=`, `*%=`, `+|=`, `-|=` and `*|=`, where Rust writes `x = x.wrapping_add(e)`.

```weir
let n = 47;
n /= 5;        // 9
n %= 5;        // 4
n <<= 1;       // 8
let h: u8 = 250;
h +%= 10;      // 4
```

**`?` returns in a function that returns a `Result`, and throws elsewhere.** In a function or closure whose result type is a `Result`, `e?` returns the `Err` from it, as in Rust (converting it through a `from` variant, below). Anywhere else it throws the `Err` through the `Throw<E>` in the function's row, so the function's result type is the plain value (lesson 5), and `catch` turns such a body back into a `Result`. The signature decides, not which handlers are in scope. A linear value whose type names `#[on_abort = f]` is consumed by `f` on that early return, as on an abort; any other linear value live there is R-Linear.

```weir
use std::result::{catch};

fn both(a: Int, b: Int) -> Int with Throw<Str> {
    parse(a)? +% parse(b)?
}

fn both_result(a: Int, b: Int) -> Result<Int, Str> {
    catch(|| parse(a)? +% parse(b)?)
}
```

**`?` converts through a declared variant, not `From`.** Where Rust's `?` calls `From::from` into whatever error type the function returns, Weir's wraps an error only by a variant its target enum declares with `from`, thiserror's `#[from]` written into the language: with `enum AppError { from Sql(SqlError) }`, `query()?` on a `Result<_, SqlError>` returns `Err(AppError::Sql(e))` from a function returning `Result<_, AppError>`, and where it throws, with a `Throw<AppError>` in scope, throws `AppError::Sql(e)`. Where it throws, a `Throw<SqlError>` in scope is used first, unchanged; two enums in scope that both convert `SqlError` are an error naming each, and `.map_err(…)` picks one. Nothing is found by inference, so the "type annotations needed" that made Rust stop converting inside an unannotated `try` block (RFC 3721, homogeneous `try` blocks) has no counterpart: under `catch(|| …)` with nothing fixing its error type, `?` keeps its operand's type, as Rust's `try` now does, and with `let r: Result<T, AppError> = catch(|| …)` it converts. There is no `impl From` to write and no orphan rule: every conversion of `AppError` is in its declaration.

```weir
enum SqlError: copy {
    Timeout,
}

enum AppError: copy {
    from Sql(SqlError),
}

fn query() -> Result<Int, SqlError> {
    Err(SqlError::Timeout)
}

fn load() -> Int with Throw<AppError> {
    query()?
}
```

**`?` on an `Option`** returns `None` early from a function whose result is an `Option`, as in Rust, and is an error anywhere else. To throw instead, name the error first: `o.ok_or("nothing")?`.

**`o ?? d` is `unwrap_or_else` without the closure.** It is `match o { Some(v) => v, None => d }`: `d` runs only on `None`, and runs where it is written, so it may be `return None`, `continue`, `break` or a `throw`, and a `return` in it leaves the function, not a closure. `let x = o ?? return 0;` is Rust's `let Some(x) = o else { return 0 };`. It takes an `Option` only; on a `Result`, write `r.ok() ?? d` or `unwrap_or_else`. As one token, `x??` is the operator, where Rust's `x??` is two `?`: write `(x?)?`.

```weir
fn first(o: Option<Int>) -> Option<Int> {
    let x = o?;
    Some(x +% 1)
}
```

**A device's error is an `ErrorKind`; your own is an `Error<M>`, both in `std::error`.** `std::fs`, `std::net`, `std::memfs` and `std::io` answer `Result<T, std::error::ErrorKind>`, a `copy` enum where Rust's `io::Error` is a struct holding a kind and maybe the OS number. Each kind a system call answers is exactly one errno, so nothing is lost: `e.errno()` is Rust's `raw_os_error()`, `Some(n)` for each of them, and `ErrorKind::from_errno(n)` the other way. Five kinds have no errno (`errno()` is `None`), four of them Rust's: `UnexpectedEof`, which `std::net::Socket::recv_exact` answers when the peer closes mid-message (Rust's `read_exact`), `WriteZero`, which `send_all` and `std::io::write_all` answer when a write moves nothing (Rust's `write_all`), `InvalidData`, `Dir::read_to_string`'s for a file that is not UTF-8, and `Other`, which no function of std answers and a program's own errors carry; the fifth, `TooLong`, is an input past the limit its reader was given, which in Rust `take(n)` cuts short in silence. Where Rust merges two errnos into one kind, Weir names both (`EPERM` is `NotPermitted`, `EACCES` `PermissionDenied`), and an errno with no kind of its own is `Uncategorized(n)`, Rust's name, which keeps the number (lessons 20 and 24). One errno has two kinds: `EXDEV` is `LeavesDirectory` where `std::fs` resolves a path that leaves its `Dir` (cap-std's "a path led outside of the filesystem"), and `CrossesDevices`, what `from_errno(18)` makes, for a rename between two file systems. The enum is exhaustive, with no `#[non_exhaustive]`; a variant is written bare where the type is known (`Err(NotFound)`), and `f"{e}"` is the C library's text for it (`LeavesDirectory`'s is its own). Below std the number is bare: the effects' ops a handler implements (`open_errno`, `recv_errno`, …) and the prelude's `Stdin` and `Env` answer the kernel's errno as an `Int`, which `std::error::kinded(r)` makes a kind. For an error of your own, `std::error::Error<M>` is Rust's `io::Error` with the boxed `dyn Error` made a type parameter: `Error::new(InvalidData, "bad header")` is an `Error<Str>`, `copy` and allocation-free (`expect` takes it), a message built at run time is an `Error<String in r>` (`expect` refuses an error that frees: match it), `?` turns a device's `Err(kind)` into one, and its `Display` and `Debug` are Rust's (`No such file or directory (os error 2)`).

```weir
fn describe(r: Result<Reader, ErrorKind>) -> Int with Fs, Alloc {
    match r {
        Ok(_) => 0,
        Err(NotFound) => 1,
        Err(Uncategorized(n)) => n,
        Err(e) => {
            event(String::from_fmt(f"{e}")); // `Path leaves the directory it is resolved beneath (…)` for `/etc`
            e.errno() ?? 0
        },
    }
}
```

**`io::Write` is an effect.** Where Rust takes `W: Write` or `&mut dyn Write`, a Weir function writing bytes has `std::io::Write` in its row and calls `write_all(b)?` or `write_fmt(f"…")?` (Rust's `write!`), and its caller picks the sink: `BufWrite(&mut buf)` (Rust's `Vec<u8>`), `StdoutWrite`, `StderrWrite`, `FailingWrite(BrokenPipe)` for a test, `SharedBufWrite(&m)` over a `Mutex<Buf<u8>>` for one of code that suspends, or a handler of your own, a layer included (`handler Upper for Write with Write`). Its operations answer an `ErrorKind` at once (`tail`), so it serves memory, the standard streams and layers; a file is written through `std::fs::BufferedWriter`, a socket through `std::io::WriteBuffer`.

**`io::Read` is a closure.** Where Rust takes `R: Read`, a Weir function takes `from: fn(&mut [u8]) -> Result<usize, ErrorKind>`, and its caller writes the source: `|b| socket.recv(b, None)`, `|b| file.read_next(b, &mut at)`, `|b| read_slice(data, &mut at, b)` for Rust's `&[u8]` as a `Read`. A trait's method cannot wait, as a file's and a socket's read may; a closure can, and what it performs is its caller's row. `std::io` has `read_exact`, `read_record` (which tells an end between records from one inside), `read_rest` (`read_to_end`, its limit a parameter) and `copy` over them, and a `ReadBuffer` is `BufReader` without the reader inside: `r.next_line(from)?`, `r.read_exact(&mut b, from)?`, `r.peek(n, from)?`.

**A strategy chosen once is a handler, and a private `Result<(), E>` chain is a `Throw`.** Your own code becomes effects as std's does (docs/idioms.md §29). Where Rust takes a strategy as a type parameter (`fn search<S: Store>(s: &mut S)`), as a `Box<dyn Store>` or as an `enum` matched at each use, Weir declares the operations the code needs as an effect, writes one handler per strategy, and installs the one wanted where the choice is made: `with Table(&mut t) { search() }`. The code names the effect in its row instead of taking it as an argument, and it is compiled once per handler, a static call as a monomorphised Rust generic is (traits elaborate to effects, design.md decision 13), with no branch per use as an `enum` has. Where Rust's private helpers answer `Result<(), E>` or `Option<()>`, every call written with `?` and every exit with `Ok(())`, Weir's have `Throw<E>` in their rows and `throw(e)` where they fail; their calls are statements, and the caller that wants a `Result` writes `catch(|| …)` (a callback handed to another function still answers a `Result`, idioms.md §24). Where Rust code reaches for `eprintln!` to see what a run did, Weir code calls `debug(f"…")` with `Log` in its row, and `main` picks the sink (below).

**Files are `Dir`, `Reader` and `Writer`, not `File`, and opening is a method, not `OpenOptions`.** There is no ambient path: Rust's `File::open("x")` resolves against the process's directory, Weir's `dir.open(b"x")` beneath a `Dir` the code was handed (`std::fs::cwd()` in `main`, which needs the root's `Sys`, `named(path)` for a path the command line names, or `preopen`), and an absolute path or a `..` leaving it is `LeavesDirectory`. What a handle may do is its type: `dir.open(p)` is a `Reader` (Rust's `File::open`), `dir.create(p)` a `Writer` that creates or empties the file (`File::create`), `dir.create_new(p)` one that must not exist (`File::create_new`), and `open_or_create`, `open_rw`, `truncate` and `open_dir` are the other combinations the device accepts. Rust's `OpenOptions` builds the same combinations from flags and rejects the invalid ones (`.truncate(true)` without `.write(true)`, `.create(true)` alone) at run time with `InvalidInput`; Weir has no flags, so none can be written. A `Dir` and a `Reader` close when dropped, as a `File` does. A `Writer` does not: it is `linear` (lesson 8), and the normal path must call `w.close()?`, which syncs, closes and answers whether the data reached the device, where Rust's `Drop` for `File` discards that error and its docs send you to `sync_all` first. On an abort, a `?` included, the `Writer` is closed for you (its type names `#[on_abort = abandon]`), the close's answer dropped since an error is already on its way: `let f = dir.create(b"out")?; f.write_all(data)?; f.close()?` is the whole of Rust's `fs::write`, and `dir.write_all(path, data)` and `dir.read_all(path)` are its one-call forms. `w.write_all(data)` writes at the `Writer`'s cursor and loops over short writes, as Rust's `write_all` does; `write_at`/`write_all_at`/`read_at` are Rust's `FileExt::write_at`/`read_at`, and `seek(at)` moves the cursor.

**`OpenOptions` is a method, or a `Create`.** `dir.create(p)`, `create_new`, `open_or_create`, `open_rw` and `truncate` are the combinations that mean something, and `dir.create_with(p, Create { existing: Existing::Refuse, permissions: Permissions::from_mode(0o600) })` gives a file its permissions as it is made. `append(true)` is `dir.append(p)`, whose `Appender` has no cursor: each `write` goes to the end the file has then. `fs::hard_link` is `dir.hard_link(a, b)` and `File::set_len` `w.set_len(n)`; `dir.rename_new(a, b)` and `dir.exchange(a, b)` are Linux's `RENAME_NOREPLACE` and `RENAME_EXCHANGE`, which Rust's std does not reach. `File::lock` is `std::filelock::lock(dir, path, Exclusive, until)`, which opens the file itself, takes a deadline, can be cancelled and answers a guard that owns the file; `File::try_lock` is `try_lock`. `fs::copy` is `dir.copy(from, &to_dir, to)`: where Rust's gives an existing target the source's permissions, this one keeps the target's, and makes the file anew where they would let more people read it.

**`fs::metadata` is `dir.metadata(path)`, and there is no `Path::exists`.** `dir.metadata(p)` follows a link and `dir.symlink_metadata(p)` does not, as Rust's two do; `r.metadata()` on an open `Reader` or `Writer` is `File::metadata`. `Metadata` is `copy` and has Rust's methods with the Unix `MetadataExt` ones beside them (`file_type`, `is_dir`, `len`, `permissions`, `modified`, `created`, `ino`, `nlink`, `mode`, …); a time is a `std::calendar::Timestamp`, and one the file system keeps no record of is `Err(Unsupported)`, as Rust's `created()` answers. `file_type()` is the enum `FileType` (`File`, `Directory`, `Symlink`, `Fifo`, `CharDevice`, `BlockDevice`, `Socket`), which a `match` takes apart where Rust has an opaque struct asked through `is_*` methods and `FileTypeExt`, and `Permissions::mode()` is the permission bits alone (Rust's `PermissionsExt::mode` is the whole `st_mode`, so code masks it). Rust's `Path::exists` reads any error as absence, which Rust regretted with `try_exists`; Weir has only `dir.try_exists(p)`, `Ok(false)` for a missing name and the error otherwise. `fs::read_dir` is `dir.read_dir()`, a `Buf<DirEntry>` read at once, each entry's `file_type()` from the listing (no `metadata` call per name), and `fs::read_link` and `os::unix::fs::symlink` are `dir.read_link(p)` and `dir.symlink(original, link)`, a link's target left unresolved until it is used beneath the `Dir`.

**`if let`, `while let` and `let … else` are a `match`.** They read as in Rust, let chains included (`if let Some(x) = o && x > 3 { … }`), and each is the `match` it abbreviates. So a value tested by value is moved whichever way the test goes, where Rust moves only what a pattern that matched binds: the `else` of `if let Some(name) = n` may not use `n` (``error[W-Move]: use of moved value `n` ``), so test a borrow when the value is needed again.

**Array patterns take `copy` elements by value, others by borrow; slice patterns are Rust's.** `let [a, b, c] = arr;` and `match arr { [0, x, _] => … }` read as in Rust, and `let e: [i32; 0] = [];` makes an empty array where the type is written. Where Rust moves non-`Copy` elements out of an array by a pattern, Weir moves no element out of an array: `let [a, b] = tags;` of non-`copy` `Tag`s is `error[S-Match]` naming `let [a, b] = &tags;`, which binds `&Tag`s. A pattern on `&mut arr` binds one element, since each element's `&mut` lends the whole array; an array of `const` length or of bytes is read by index. Over a slice, `[first, .., last]`, `[head, tail @ ..]` and `[b'*', rest @ ..]` match as in Rust, and `b"oct"` among them is `[b'o', b'c', b't']`; two differences in this version: a rest binder over an array (`let [a, rest @ ..] = arr;`, where Rust binds `[T; N-1]`) is refused, match `&arr[..]`, and a byte view's element is not bound (Rust's `&u8`): test it with a literal or `_` and read `w[i]`.

**Guards, ranges and `@` are Rust's, with three differences.** `Some(n) if n > 9 =>` runs its arm when the guard holds and otherwise goes on to the next arm; a guarded arm covers nothing, and what the guard compared the arm may rely on, so `Some(i) if i < v.len() => v[i]` needs no bounds check. `b'0'..=b'9'`, `0..10`, `5..` and `..=9` match integers, bytes and chars, and coverage is by interval, so `0..=127 | 128..` covers a `u8` with no `_`. `t @ Op(_)` binds the value a pattern tested. The differences: inside a guard a non-`copy` binder is a `&T` of its part, where Rust gives a `T` place, so `Some(s) if s.len() > 0` reads as in Rust but passing it on is `check(s)`, not `check(&s)` (a `copy` binder is its value); a by-value `match`'s guard may write the scrutinee's variable, since the `match` has already taken the value apart (Rust refuses, E0510); and `@` by value cannot bind both the whole and a non-`copy` part, as in Rust 2021.

```weir
fn show(n: Option<Name>) -> Int {
    if let Some(name) = &n {
        event(name.text);
        1
    } else {
        missing(&n)
    }
}
```

**`for x in [1, 2]` gives values, as in Rust 2021; `chunks_exact(n)` takes any length; a byte string may span lines.** An array of `copy` elements is iterated by value, the array copied once at entry; over an array of other elements `for x in a` is an error naming `&a` and `&mut a`, since Weir has no by-value iterator that moves elements out of an array. `for c in s.chunks_exact(n)` takes a `usize` expression as Rust's does, a `panic` when it is 0 in a function with `Panic` (a positive literal also makes the chunk's length a fact, so `c[3]` under `chunks_exact(4)` needs no `Panic`). `b"…"` may hold newlines as `"…"` does, each the byte `\n`.

**`&p` patterns copy through a borrow, as Rust's do.** `while let (Some(&x), Some(&y)) = (a.get(i), b.get(j))` binds `x` and `y` as the `Int`s the `Option<&Int>`s point to, and `for &x in &xs` copies each element. The value bound must be `copy`: `Some(&s)` over an `Option<&String>` is `S-Match`, whose fix is Rust's, drop the `&` and bind the borrow. One `&p` matches an `&mut T` too; `&mut p` is a parse error that says so.

**String and byte-string literals are patterns, compared by `==`.** `match cmd { "scan" => …, "loop" | "spin" => …, _ => … }` over a `Str` and `match arg { b"scan" => …, _ => … }` over a `&[u8]` read as in Rust, inside `Some(…)` or a tuple and under a guard too; the arms' literals are compared in order, one `==` each, and a `match` on strings needs a `_` or a binder arm, as in Rust. Where Rust writes `match s.as_str()` for a `String`, Weir matches its bytes, `match s.as_bytes() { b"scan" => … }`, as it does a `Buf<u8>` argument's: a literal does not match a `String`, a `Buf<u8>` or a `&Str` (`*s` does), and a byte-string literal does not match a `Str`, nor a string literal a `&[u8]` (`error[S-Type]` naming the type matched).

**A `&T` is `Eq`, `Ord`, `Hash`, `Debug`, `Display` and `Clone` where `T` is, as in Rust.** `assert_eq(v.get(0), Some(&3))`, `f"{v.first():?}"`, `xs.iter().max()`, `names.sort()` of a `Buf<&String>` and `HashMap<&String, Int>` are written as in Rust. Three things differ. An `&mut T` inside another type has none of them: read it through `&*x`. In a function generic over `T: Ord`, a type built from `T` has no `Ord` there, `&T` and `Option<T>` alike: compare the values themselves, `a.cmp(b)`, in a loop. And the key of `max_by_key` and `min_by_key` owns what it holds: for a key that borrows its item, `ps.iter().max_by(|a, b| a.name.cmp(&b.name))`.

**A literal argument needs no `&`.** Where Rust writes `v.contains(&3)`, Weir writes `v.contains(3)`: a literal, or a `Str` value, is lent where the callee declares a `&T`. The `&` may be written too; any other value needs it, as in Rust.

**Type arguments follow the function's name.** `Vec::<i64>::new()` is `Buf::new::<Int>()`; `Buf::<Int>::new()` is `S-Parse`, with the edit.

**No macros and no `#[derive]`.** `vec![…]` and `#[derive(Eq)]` are parse errors. Formatting is an interpolated literal, `f"x is {p.x}"`, which is `format_args!`: a borrowed `Display` value whose holes are evaluated where it is written, written straight into a sink with no `String`: `println(f"…")`, `s.push_fmt(f"…")`, `out.write_fmt(f"…")`, `info(f"…")`. Unlike `format_args!`, it may be bound and used again, `let line = f"…";`, until the block of its holes ends. `format!` is `String::from_fmt(f"x is {p.x}")`, the owned `String` a result, a field or `event` takes. A hole takes Rust's format specification after its expression, with Rust's meaning: `{x:?}`, `{b:02x}`, `{n:+08}`, `{name:>12}`, `{r:.3}`, `{r:e}`, `{s:─^20}`. Not taken: `{:#?}`, a width or precision from an argument (`{x:w$}`, `{x:.*}`: a run-time one is `f"{Spec { width: w }.int(&n)}"`, of `std::string::Spec`), positional or named arguments (a hole holds the expression itself), and `{:x?}`. A hole borrows its expression, so `{b[i]:02x}` of a byte view is refused (bind `let x = b[i];` and write `{x:02x}`); a call, `{r.direction():?}`, and a plain string literal, `{id("a")}`, are holes, but a literal holding `\"` is a parse error. Where Rust leaves a spec to the impl, Weir's views apply it to the whole text the same way for every type: a width pads a `Debug` text or a `Display` of yours (Rust pads a derived `Debug` field by field, and a `write!` impl not at all), and `+`, `#` or `0` on a type that is no number is an error (Rust ignores them). `Display::fmt` takes no `Formatter`: it performs the effect `Fmt` (`put_str`, a field's `fmt()`), whose handler is the sink, and can do nothing else, so it cannot fail and a sink may run it twice. `{:?}` is `std::debug::Debug`, whose method is `debug` (a `fmt` on both traits would be ambiguous), shown by a `{x:?}` hole or through `debugged(&x)` in any sink; it prints as Rust's does but for byte views and `Buf<u8>`, which print as `b"GET /\r\n"`, not as a list of numbers. A derive is a *named impl* a type opts into (lesson 16), and `==` on a struct without one names the line to add: `impl Eq for Point = DeriveEq;`, `impl Debug for Point = DeriveDebug;`, `impl Default for Config = DeriveDefault;`. Derives build what serde's and `Clone`'s do, owned memory included: `impl Decode for Config = DeriveDecode;` serves a struct of `String`s, `Buf`s and `Box`es, and `(String, Int)` clones and decodes, with no bound beyond `Clone` or `Decode` on the parts.

```weir
use std::cmp::{Eq, DeriveEq};

struct Point: copy {
    x: Int,
    y: Int,
}

impl Eq for Point = DeriveEq;
```

**`assert_eq!` is `std::test::assert_eq`, and it prints by `Debug`.** It takes its operands by value, as any call does, and drops them, so its row names `Free` (a test's `with Alloc` serves); `assert_eq_ref(&a, &b)` compares borrows where the values must live on or the function has no `Free`. `assert_ok(r)`, `assert_err(r)` and `assert_some(o)` answer the payload, checking the shape a test expects. `std::cmp` has `min`, `max`, `clamp` and `Reverse` (`Reverse(x)`, matched `Reverse(x)`, read `r.0`), and `Order` has `then`, `reverse` and `is_lt`; `min` and `max` take `forget` values only, so compare two `String`s with `cmp` and keep the one wanted.

**`Result::expect` shows the error, as Rust's does.** `cwd().expect("no working directory")` on an `Err(NotFound)` halts with `no working directory: NotFound`, and `unwrap()` with ``called `Result::unwrap()` on an `Err` value: NotFound``: the error by its `Debug` text, so its type needs `Debug`, as in Rust (`impl Debug for MyError = DeriveDebug;`, else `R-Canon`, whose help names that line); `unwrap_err` and `expect_err` show an `Ok`'s value the same way. A handler of the `Panic` (`catch_panic`, `expect_panic`) sees the message alone: a `Panic` carries a static `Str`, and the error's text is in the root's halt only. Running a `Debug` impl may diverge, which Weir's rows track: code within `realtime` and a `terminal` clause unwrap with `r.ok().unwrap()`, `r.ok().expect("m")` or a `match`, which show nothing. Unlike Rust, `expect` drops the error with no capability, so an error that owns memory, a `String`, is not one it takes (`R-TypeBound`): match it, or `map_err` it to a type that frees nothing, first.

**Paths work as in Rust.** `use std::fs;` then `fs::Fs`, or `use std::fs::{Fs};` then `Fs`, and a path works wherever a name does (`with fs::Fs`, `T: cmp::Ord`, `impl string::Display for P`). A path from `std` or from a dependency's name needs no `use`, as with Rust's extern prelude: `std::env::args_len()` loads `std::env` (the call still needs `with Env`, as every call needs its callee's row). A path from a module of your own package needs its `use`, since Weir has no `crate::`. Unlike Rust, where a local item named `std` shadows the crate, a file that declares or imports an item named `std` makes every `std::…` path in it ``error[S-Name]: `std` is ambiguous: this path starts at the standard library, and this module also declares an item `std`; rename that one``.

**A variant is in its enum's namespace, and also in scope bare where that is unambiguous.** `Ty::Unit` and `Expr::Unit` may both exist, and a variant may be named `Unit`, `Int` or `Ok`, as in Rust. Unlike Rust, a bare `Named(3)` needs no `use Ty::*`: the variants of the module's own enums, of variants imported by name and, below those, of enums imported by type name (`use ast::{Ty};`, Rust's glob) are in scope by their own names, so long as exactly one enum in scope has the name and nothing else takes it. A bare name two enums share is ``error[S-Name]: `Lit` names a variant of `Expr` and of `Ty`: write `Expr::Lit` or `Ty::Lit` ``, and a bare `Ok` or `Unit` is always the prelude's or the built-in type. A struct takes the bare name from a variant of its name: beside `struct Var {}`, the variant `Expr::Var` built bare, `Var(1)`, is ``error[S-Name]: unknown function `Var` ``, so write `Expr::Var(1)` (a pattern `Var(n)` still finds the variant).

**An enum is laid out as Rust's `#[repr(C, u8)]`, with one niche: a pointer's null.** Its tag is the smallest unsigned integer that numbers the variants (`u8` up to 256, then `u16`), stored first, then each variant's fields as a C struct at the most aligned field's alignment; an enum of one variant stores no tag, and one of a field-less variant and a variant holding only a borrow or a `Box` is that pointer, null for the field-less one, as Rust's null pointer optimisation makes it. So a field-less enum is 1 byte, `Option<u64>` 16 and `Option<&T>` and `Option<Box<T>>` 8, as in Rust, but `Option<Bool>` is 2 and `Option<char>` 8, where Rust's other niches (a `bool`'s spare values, a `char`'s) make them 1 and 4. Fields keep their declared order, so `size_of::<T>()` is a function of the declaration, the same on every target.

**Field defaults are Rust's `default_field_values` (RFC 3681), without the `..`.** `struct Options { retries: usize = 3, port: u16 }` declares a default as Rust's nightly feature does, and as there it is a constant. A literal leaves a defaulted field out by not naming it: `Options { port: 80 }`, and `Flags {}` for a struct whose every field has one, where Rust writes `Options { port: 80, .. }`. The RFC keeps the `..` so that a literal written without it still fails when a field is added; in Weir that holds for every field added without a default (`W-Arity`), and a field added with one is meant to be left out. Privacy is the RFC's: a private field, defaulted or not, keeps another module's literal out. Three differences: a default is evaluated once where it is declared, so one that panics stops the build whether or not a literal uses it; its type names no type parameter of the struct (Weir has no const generics); and `std::default::DeriveDefault` does not read it: `impl Default for Options = DeriveDefault;` still gives each field its type's `default()`.

**Struct-like variants and `..base` are Rust's, with two differences.** `Rect { w: Int, h: Int }` is declared, built and matched as in Rust, and `Opts { depth: 3, ..o }` takes the fields not given from `o`, evaluated last. First, a variant written with braces is built and matched only with braces, and one written `P(Int)` only with parentheses: `P { 0: x }` is not a form. Second, an update that takes a field that is not `copy` consumes the whole of `o`, destroying the fields it replaces, where Rust moves out the fields taken and leaves the others usable; one that takes only `copy` fields leaves `o` as it was, as in Rust. So `..*r` and `..self.opts` work where every field taken is `copy` and are `W-Move` at each other field. A struct with a private field is updated only in its module, as in Rust since RFC 736. A field of a variant may have a default, as a struct's may.

**A `const` is a frozen value, copied at each use.** As in Rust, `const NAMES: [&str; 4]` becomes `const NAMES: [Str; 4] = ["left", "right", "top", "bottom"];`, and tables of numbers, tuples, `forget` structs and enums, nested arrays and byte views (`const AMBIENT: &[u8] = b"_";`) are `const`s too. What owns storage is not: a `const` of `Box<T>`, `[Box<T>; N]` or a `String` is ``error[W-Const]`` naming the rewrite, a function returning the value or a local. Borrowed, a `const` is Rust's promoted static: `&NAMES` is the one table in read-only memory, copied by nothing, and `fn names() -> &[Str] { &NAMES }` returns it where Rust writes `&'static [&'static str]`; `&[1, 2]`, `None => &0` and `&[]` are promoted the same way. A `const` stands in a pattern and among a function's statements as in Rust; in a pattern it is an integer, `char`, `Bool`, `Str` or `&[u8]` written as a literal or operators over them.

**`const fn` is needed only across packages.** A `const` calls any function of its own package whose row the compile-time root supplies, marked or not. A function of another package, std's included, it calls only when that package declares it `pub const fn`, as Rust requires of every function a `const` calls; std's integer methods and a byte's `is_ascii_*` are. Calling an unmarked one is ``error[R-Comptime]`` at the call. Trait methods take no `const`, as in stable Rust.

**`const _` is a compile-time check, as in Rust.** `const _: Unit = examples();` is evaluated while the program compiles, so a panic in `examples` is `error[R-Comptime]`; nothing can name it, a module may declare several, and it is never reported unused, nor are the functions only it calls. Unlike Rust, `pub const _` is `S-Name`.

**A function may be named like a built-in.** The built-in functions (`push`, `pop`, `replace`, `add`, `slice`, `unwrap`, …; `docs/reference.md` §10 lists them) are not reserved: a `fn replace` of yours is accepted, and a call by that name, in its module and in a module that imports it, is your function. The operators and methods that stand for a built-in (`a + b`, `o.unwrap()`) still reach it. Only `event` and `abort`, expression forms written as calls, name no function and no local: ``error[S-Name]: `event` is a built-in expression form; it cannot name a function``.

```weir
fn replace(x: Int) -> Int {
    x +% 1
}

fn main() -> Int {
    replace(41)
}
```

**A container's `From`, `FromIterator` and `Eq` are written as in Rust.** std has no `From`; declare it and implement it: `impl<T> From<Stack<T>> for Buf<T>` is called `Buf::from(s)`. `std::iter::FromIterator` is std's, implemented by `Buf`, `Deque` and `String` (from `char`s), each building in the region the caller names: `impl<T: owned + drops {Alloc}> FromIterator<T> for Stack<T> { fn from_iter<I: Iterator<Item = T> + drops {Alloc}, r>(iter: I) -> Stack<T> in r with I::E, Alloc in r { … } }` is called `Stack::from_iter(v.iter().copied())`; `impl<T: Eq> Eq for Set<T>` may compare its `Buf<T>` field with `==`, and a tree's `eq` its children. Four limits remain. A method with type parameters is a function of each implementing type, not an operation of the trait, so generic code cannot call `C::from_iter` through a bound `C: FromIterator<T>` (Rust's `collect::<C>()`): `it.collect()` builds a `Buf`, `Deque::from_iter(it)` a deque, and Rust's `collect::<Result<Vec<_>, _>>()` is `it.try_collect()`, a `Result<Buf<T>, E>` that pulls no further than the first `Err`. A `FromIterator` impl whose element type needs another trait (`K: Hash + Eq`, `T: Ord`) is `error[R-Canon]`, since the trait has no operation whose row that trait's capability fits in: `HashMap`, `HashSet`, `BTreeMap`, `BTreeSet` and `BinaryHeap` have an inherent `from_iter` instead, called the same way (`HashMap::from_iter(pairs.into_iter())`). A type implements a trait once whatever the trait's arguments, so `String` is built from `char`s and not also from `Str`s. And an impl's `drops {Alloc}` bound on a canonical impl that destroys `T`s (`impl<T: drops {Alloc}> From<Stack<T>> for Buf<T>`) is refused: write `T: owned + forget` there, or keep the destruction in an inherent method (research/trait-shapes.md (d4)).

**`HashMap`, `HashSet` and `BinaryHeap` are Rust's, with `entry` spelled as two methods.** Rust's `*m.entry(k).or_insert(0) += 1` is `*m.get_or_insert(k, 0) += 1` and `m.entry(k).or_default().push(x)` is `m.get_or_insert_with(k, || Buf::new()).push(x)`: one hash and one probe, the key dropped on a hit. A hit allocates nothing, `insert`'s included: Rust's `insert` reserves room before it probes (hashbrown's `find_or_find_insert_index`), so replacing a value at capacity can grow the table, where every Weir insert grows it only for a key the map lacks, as Rust's `entry` does. Where only a borrowed key is at hand, `m.get_or_insert_from(&k, |k| (k.clone(), 0))` makes the owned key only on a miss, which is hashbrown's `entry_ref`, the answer to `entry` cloning a key a hit throws away. Rust's `m.get("ada")` on a `HashMap<String, V>` goes through `K: Borrow<Q>`; here the key type names its one borrowed form, `impl KeyView for String { type View = &[u8]; … }` (`std::cmp`), and the lookups by it are `m.get_view(b"ada")`, `get_mut_view`, `contains_view`, `remove_view` and `get_or_insert_view(q, |q| (key, v))`, one hash and no key made (a `Str` passes `s.as_bytes()`, a `Utf8View` `v.bytes()`, a struct key a view of its own such as `(u32, &[u8])`). There is one borrowed form per key type, not Rust's many, because a trait's other arguments are fixed by its `Self` (coherence, R-Canon clause 1): `String: Borrow<str>` beside `String: Borrow<[u8]>`, or hashbrown's `&[u8]: Equivalent<String>` beside `Equivalent<Buf<u8>>`, are two impls of one trait for one type, `error[S-Coherence]`. `BTreeMap` has no `KeyView` lookups: its `get_by(|k| k.as_bytes().cmp(b))` takes the comparison. `BTreeMap` has the same three, each one descent of the tree, so the two maps are interchangeable at a call site. There is no `Entry` enum: its vacant arm's `insert` would answer a borrow into an enum payload, which R-ShapeStable refuses. `iter()`, `keys()` and `values()` yield borrows for every key and value type, as Rust's do (`.copied()` for copies); `values_mut()` and `iter_mut()` are lending cursors. `insert` of a present key keeps the stored key and drops the new one, as Rust's does. Every constructor and growing method serves the collection's region (`let m: HashMap<u64, Buf<u8>> in heap = HashMap::new();` in a function `with Alloc in heap`). `BinaryHeap::peek_mut`'s guard is `h.update_top(|t| …)` and `h.replace_top(x)`, each one sift; `from_buf` heapifies in O(n). What a generic owned key or value is stored from another container needs `owned` (`extend`, `append`): a `K` that may hold a borrow of the iterator it came from is R-Loan otherwise. A min-heap is `BinaryHeap<Reverse<T>>` (`std::cmp::Reverse`), and `{:?}` prints each as Rust's does: `debugged(&m)` shows `{"a": 1, "b": 2}`, a set `{1, 2}`, a heap `[3, 1, 2]`, in iteration order.

## Numbers

**Integer literals take their type from the context**, else `Int` (64-bit signed). `7u16` fixes it with a suffix. Nothing converts implicitly: `n +% b` with an `Int` and a `u8` is ``error[W-Type]: expected `Int`, found `u8` ``, a literal out of range is an error (`R-IntLit`), and `1` is never a float (`x * 2` on an `f64` is an error; write `2.0`).

```weir
let a = 7;        // Int
let b: u8 = 7;    // u8
let d = b +% 1;   // u8: the literal follows `b`
let e = 1.5;      // f64
```

**There is no `as` cast.** `x as u8` is a parse error that names the four forms: `T::from(x)` widens and cannot fail; `T::try_from(x)` answers an `Option`; `x.wrap::<T>()` keeps the low bits, as Rust's `as` does; `x.sat::<T>()` clamps to `T`'s range. `x.nearest::<f64>()` goes from an integer to a float. An enum's `d as usize` is `d.ordinal()`, once the enum takes `impl Ordinal for Dir = DeriveOrdinal;` (`std::cmp`), not a hand `match`. `T::from` takes only what fits on every target: `u64::from(n)` of a `usize` and `usize::from(n)` of a `u32` widen, while `Int::from(n)` of a `u64` is `R-Convert`, so write `n.wrap::<Int>()` or `Int::try_from(n)`. `as` renames an import, as Rust's does: `use std::buf::{Buf as B};`, `use std::cmp::max as biggest;`, `use std::buf as b;`. There is no `use … as _`, since calling a trait's methods needs no `use` of the trait.

```weir
let wide = Int::from(200u8);                    // 200
let narrow = u8::try_from(300) ?? 0u8;          // None, so 0
let low = 300.wrap::<u8>();                     // 44
let top = 300.sat::<u8>();                      // 255
```

**Overflow traps in every build.** `+`, `-`, `*`, `/` and `%` panic on overflow and on division by zero, release builds included. The operators that never trap say so: `+%` wraps, `+|` saturates, and `checked_add` answers an `Option` (likewise for `-` and `*`).

```weir
let a = 250u8;
let w = a +% 10u8;            // 4
let s = a +| 10u8;            // 255
let c = a.checked_add(10u8);  // None
let t = a + 10u8;             // halt "integer overflow"
```

**Rust's numeric methods are there, under Rust's names, with no `use`.** `pow` and its `checked_`, `saturating_` and `wrapping_` forms, `div_euclid`, `rem_euclid`, `abs`, `unsigned_abs`, `abs_diff`, `signum`, `checked_neg`, `min`, `max`, `clamp`, `isqrt`, `ilog2`, `ilog10`, `next_power_of_two`, `leading_ones`, `reverse_bits` and `midpoint` are `std::num`'s, on every integer type; the trapping ones trap where Rust's panic, so they need `Panic` as `*` does. Rust's `wrapping_add`, `wrapping_sub` and `wrapping_mul` are the operators `+%`, `-%` and `*%`, and there is no `wrapping_div` (test the divisor, then `/`). `f64::PI`, `x.sin()`, `x.ln()`, `x.powf(y)`, `x.hypot(y)` and the rest of Rust's float methods are `std::math`'s, written in Weir from musl's C rather than bound to the platform's libm, so a program prints the same digits under `weir run` and on every native target. Three differences: a count of bits or digits is of the type it is taken of, where Rust's is a `u32` (`x.count_ones()`, `x.ilog2()` and `x.ilog10()` of a `u64` are `u64`s); `powi` is `powf` at an integer exponent (below 1 ULP, where Rust's repeated multiplication drifts); and `f32` functions compute in `f64` and round once.

```weir
let r = (-7).rem_euclid(3);      // 2, where `%` gives -1
let m = i32::MAX.midpoint(1);    // 1073741824, no overflow on the way
let p = 2u8.checked_pow(8);      // None
let s = (f64::PI / 2.0).sin();   // 1.0
```

**Trapping arithmetic needs `Panic`, or a proof.** A panic is an effect, so a function that uses `+` either lists `Panic` in its row or shows the checker the operation cannot overflow, with a dominating `if` over named values (lesson 12). `(a + b) / 2` with neither is `error[R-OverflowFact]`. `main` may list `Panic` too (`fn main() -> Int with Panic`): the root supplies it, and a trap halts the program. A closure takes its row from its body, so `.map(|x| x + 1)` traps where the enclosing function holds `Panic`. The method of an impl of a trait with no associated row has the row the trait gives it, which you cannot extend: write `x +% 1` or `x.checked_add(1)` there, as the error says.

```weir
fn mean(a: Int, b: Int) -> Int {
    if 0 <= a < 1000 && 0 <= b < 1000 {
        let sum = a + b;
        sum / 2
    } else {
        0
    }
}

fn mean_trap(a: Int, b: Int) -> Int with Panic {
    (a + b) / 2
}
```

## Bytes, slices and text

**A slice pattern can borrow a fixed-width part.** In `[tag @ ..[4], body @ ..]` the first four elements bind together as a slice, not a copied array. A shorter input doesn't match. The brackets after `..` give the width; `tag @ [..4]` instead tests a nested pattern.

**`&[u8]` is a slice of `u8`, as in Rust.** `&[u8]` (a string literal's `as_bytes()`, a `Buf<u8>`'s `&v[..]`, a borrowed `[u8; N]`) is the one byte view: it is indexed and measured, iterated (`for x in b` and `b.iter()` yield `&u8`), taken by any function or impl over `&[T]`, and has Rust's slice methods by Rust's meanings, `b.get(i)` an `Option<&u8>` and `b.contains(&x)` the element test, beside Rust's `[u8]` methods, which `std::bytes` writes: `b.find(p)`, `b.lines()`, `b.trim()`, `b.strip_prefix(p)`, `b.split(sep)`, `b.parse_u64()`, on a `[u8; N]`, a range `b[lo..hi]` and a `Buf<u8>` alike (the subsequence search is `b.find(p).is_some()`). `Buf::from_slice(b)` copies one, `&v[..] == b` compares a `Buf<u8>` with one, and `v.starts_with(b"GET")` works on a `Buf<u8>`. The byte operations stay specialized underneath: indexing, ranges and copies of a byte view cost what Rust's do. Every `&[T]` (`&[i32]`, `&[(u8, u8)]`, `&[Str]` for Rust's `&[&str]`) is Rust's slice: `for x in xs` yields `&T`, and `xs[i]` and `xs.len()` work. Write `for x in &v[a..b]` to borrow just those elements or `for x in &v` to walk the whole buffer. The loop takes the view once. A byte array `[u8; N]` is `copy`, as Rust's is `Copy` and as every array of `copy` elements: a by-value use copies its `N` bytes. Byte views compare and order bytewise, `b == b"put"` and `a.cmp(&b)`, and so do `Str`s, `"ab" != "ac"` and `"ab".cmp("ac") == Order::Less` (with `use std::cmp::{Order};`).

```weir
fn sum_bytes(b: &[u8]) -> Int {
    let t = 0;
    for i in 0..b.len() { t = t +% Int::from(b[i]) };
    t
}

fn sum_ints(s: &[Int]) -> Int {
    let t = 0;
    for x in s { t = t +% *x };
    t
}
```

**`Str`, `String`, `Buf<u8>`.** `Str` is a string literal's type: copyable, immutable, never allocated; it stands where Rust writes `&'static str`. `std::string::String` is owned, growable UTF-8, and every method that grows it needs `Alloc`. `Buf<T>` is Rust's `Vec<T>`, so `Buf<u8>` is bytes that are not yet known to be text; `String::from_utf8_bytes` validates them into one (lesson 22). A `String` has no `len()`: it has `byte_len()` and `char_count()`. Rust's `str` methods are on both, by Rust's names: `find`, `rfind`, `contains`, `strip_prefix`, `strip_suffix`, `split`, `splitn`, `split_once`, `rsplit_once`, `lines`, `trim`, `repeat`, `replace`, `to_lowercase`, `to_uppercase`, and on `String` `truncate`, `remove`, `retain`, `drain`. A `Str` cannot be sliced into a `Str` (no built-in makes one of part of another), so a piece, a match or a trimmed text is `&[u8]`, its bytes, which lives as long as the text; an offset is a byte offset, on a character boundary for a UTF-8 needle. Where Rust panics (`truncate` or `remove` inside a character, `drain` off a boundary, `repeat` past `usize`) Weir answers `false` or `None`, and `String::replace` takes byte views, so it answers `None` for one that is not UTF-8. The allocating ones serve any region: `let s: String in heap = "ab".repeat(3)?` under `with Alloc in heap`, as `push_str`, `push_fmt` and `join` do. `eprint`/`eprintln` are `print`/`println` to standard error (`Stderr` in the row); `std::utf8::chars_lossy(b)` iterates any bytes as `from_utf8_lossy(b).chars()` would, without allocating; `std::string::plain(x)` (and `put_f64_plain`) formats an `f64` as Rust's `{}` does, never with an exponent, where `{x}` writes `1e16`.

```weir
let lit: Str = "caf\u{E9}";
let owned = String::from_str(lit);
owned.push_str(" au lait");               // 13 bytes, 12 characters
let raw: Buf<u8> = Buf::new();
raw.push(0xFFu8);
let text = String::from_utf8_bytes(raw.as_bytes());   // Err: not UTF-8
```

**`Cow<str>` is `std::string::Cow`.** An enum as Rust's, `Cow::Borrowed(b)` (a `&[u8]`, uncopied) or `Cow::Owned(s)` (a `String`), matched as Rust's; a `Borrowed` one takes the region it is expected in and asks no capability. `Cow::from_utf8_lossy(b)` is Rust's `String::from_utf8_lossy`: it borrows `b` when it is UTF-8 and copies, U+FFFD for each invalid sequence, only when it is not; `String::from_utf8_lossy(b)` always copies, into the region asked. A `Utf8Error` answers Rust's `valid_up_to` and `error_len` and displays in Rust's words, and `floor_char_boundary` cuts text to at most `n` bytes on a character boundary. `std::debug::debug_str(b)` shows bytes holding text as Rust's `{:?}` shows a `str` (an `OsStr` where they are not UTF-8), where a `&[u8]`'s own `Debug` is the byte string `b"…"`.

**`char` is Rust's `char`, without `as`.** A `char` is a Unicode scalar value, `'a'`, `'é'`, `'\u{1F600}'`, and matches by literal (`'a' | 'e' => …`, with a `_` arm, as an integer `match` needs). The `as` casts are gone (§Numbers), so the conversions are the named ones Rust also has: `u32::from(c)`, `char::from(b)` for a `u8`, `char::from_u32(u)` answering an `Option`, `u8::try_from(c)`, and `char::from_u32_unchecked(u)` inside `unsafe`. `'a' + 1` is an error, as in Rust.

```weir
let c = 'é';
let next = char::from_u32(u32::from(c) +% 1);   // Some('ê')
let vowel = match c { 'a' | 'e' | 'é' => true, _ => false };
```

**Unicode properties are `char` methods, as in Rust.** Rust's `c.is_alphabetic()`, `is_whitespace`, `is_numeric`, `is_alphanumeric`, `is_lowercase` and `is_uppercase` are written the same, with no `use` (`std::char`, over `std::unicode`'s functions of the same names), with Rust's answers in the pinned toolchain's Unicode version; `c.to_lowercase()` and `c.to_uppercase()` are iterators over the one to three characters held inline, as `ToLowercase` is (`'ß'.to_uppercase()` gives `S`, `S`), so they allocate nothing.

**`unicode-width` and the Unicode property crates are `std::width` and `std::ucd`.** Where a Rust program adds `unicode-width`, `std::width` has its `UnicodeWidthChar::width` and `UnicodeWidthStr::width` as `char_width(c)` (`None` for a control) and `str_width(b)` over UTF-8 bytes, emoji and ligature sequences counted as the crate counts them, with `char_width_cjk` and `str_width_cjk` for `width_cjk`; bytes that are not UTF-8 count as `from_utf8_lossy` shows them. Where it adds `unicode-general-category`, `unicode-script` or regex-syntax's tables, `std::ucd` has `general_category(c)`, `script(c)`, `script_extensions(c)`, `age(c)`, the UAX #29 break properties, every binary property (`BinaryProperty::from_name(b"Emoji")`), simple case folding (`simple_fold(c)`; `fold_orbit(c)` is `SimpleCaseFolder::mapping`) and a regex's `\p{…}` by name (`class(b"Greek")`, `class_by_value(b"gc", b"Lu")`) as sorted ranges, all at the toolchain's Unicode version and none allocating. `unicode-segmentation`'s extended graphemes are `std::grapheme::graphemes(b)`, and `memchr`'s `memmem::Finder` is `std::bytes::Finder`.

**`iter_mut()` is a lending cursor; `for x in &mut v` is the loop.** `for x in &mut v` over a `Buf`, a slice, an array or a `Deque` binds `x` to `&mut` each element, as in Rust, and it is a counted loop, so `realtime` code may write it. `v.iter_mut()` exists too, but it answers a lending cursor (`std::lend::LendMut`), not an `Iterator`: `for` pulls it, each item ends at the next pull, and its adapters are the ones that drop each item before the next pull: `filter`, `take`, `for_each`, and `map`, which makes a value of each item and is an `Iterator`, so `v.iter_mut().map(|x| { *x = *x +% 1; *x }).sum()` works; one that borrows the item (`|x| &mut x.id`) is R-HandOut, where `v.iter().map(|x| &x.id)` is Rust's. There is no `enumerate`, `zip` or `collect` of the `&mut` items (write `for i in 0..v.len() { let x = &mut v[i]; … }` for the index). This is Rust's `LendingIterator` shape, which Rust itself never got into std. Rust's `IterMut<'a, T>` hands out items that live together because its `'a` names the slice, not the iterator, and its `next` is `unsafe` inside; Weir has no origin for what a field borrows, so an item borrows the cursor (research/lending-iteration.md). A `HashMap`'s values are visited in place with `for (k, v) in &mut m`, which pulls the cursor `m.iter_mut()` of `(&K, &mut V)` pairs (a cursor without adapters), with `for v in m.values_mut()` (a `LendMut`, with its adapters), or with `m.for_each_mut(|k, v| …)`, and a `Deque`'s with `for x in &mut d`, `d.iter_mut()` (a `LendMut` too) or `d.for_each_mut(|x| …)`.

**`split` and `lines` are iterators of views.** A byte view has Rust's `b.split(sep)`, `b.lines()` and `b.split_once(sep)` (`std::bytes`), and `for line in b.lines() { … }` reads as it does in Rust. `split` and `lines` answer `Iterator`s of `&[u8]` views (`std::bytes::Split`, `Lines`), each borrowing the bytes split and not the iterator, so `for (i, l) in b.lines().enumerate()`, `.zip(…)`, two `it.next()?` held at once and `let parts: Buf<&[u8]> = b.split(b',').collect();` all work; `split_once` answers two views that live together. Text is the same: `Str::split`, `Str::lines`, `String::split` and `String::lines` answer `Iterator`s of `&[u8]` pieces (`std::str::Split`, `Lines`); `b.split_str(sep)`, `b.splitn(n, sep)`, `b.rsplit_once(sep)` and `b.split_once_str(sep)` are the byte forms. The lines of a socket are `std::io::ReadBuffer`'s, `BufReader`'s with the source a closure at each call (`r.next_line(|b| socket.recv(b, None))`); standard input needs none, because the root buffers it (`std::io::read_line`).

**Checksums, digests, hex and percent-encoding are in std, not crates.** Where a Rust program adds `crc32fast`, `crc32c`, `sha2`, `sha1`, `hmac`, `subtle`, `hex` and `percent-encoding`, Weir's std has `std::hash::{crc32, crc32c}` (both `fn(crc: u32, b: &[u8]) -> u32`, folded over a stream in pieces as `crc32fast::Hasher::update` is), `Sha256`, `Sha512` and `Sha1` (`new`, `update`, `finish`, which leaves the state usable; one-shot `sha256(b)`, `sha512(b)`, `sha1(b)`), the trait `Digest` over them (`start` where Rust's has `new`), `Hmac<Sha256>` (`new(key)`, `update`, `finish`, and `verify(tag)`, Rust's `verify_slice`; one-shot `hmac::<Sha256>(key, msg)`) and `eq_ct(a, b)` (`subtle::ConstantTimeEq`, for any other secret, never `==`), `std::hex` (`Lower.encode(b, &mut out)`, `decode`) and `std::percent` (`UNRESERVED.encode(b, &mut out)`, `UNRESERVED.decode(t, &mut out)`, a form's by `FORM`). None of them allocates but to grow the `Buf` you hand it, and the digests are `copy` values on the stack. `percent-encoding` names the bytes a set escapes; `std::percent::AsciiSet` names the bytes it keeps, as RFC 3986 does, and decoding a malformed `%` is an error where the crate passes it through.
**Checksums, digests, hex and percent-encoding are in std, not crates.** Where a Rust program adds `crc32fast`, `crc32c`, `adler2`, `sha2`, `sha1`, `hmac`, `subtle`, `hex` and `percent-encoding`, Weir's std has `std::hash::{crc32, crc32c}` (both `fn(crc: u32, b: &[u8]) -> u32`, folded over a stream in pieces as `crc32fast::Hasher::update` is) and `adler32` (which starts at 1), `Sha256` and `Sha1` (`new`, `update`, `finish`; one-shot `sha256(b)`, `sha1(b)`), `hmac_sha256(key, msg)` and `eq_ct(a, b)` (`subtle::ConstantTimeEq`, the comparison a MAC check must use, never `==`), `std::hex` (`Lower.encode(b, &mut out)`, `decode`) and `std::percent` (`UNRESERVED.encode(b, &mut out)`, `UNRESERVED.decode(t, &mut out)`, a form's by `FORM`). None of them allocates but to grow the `Buf` you hand it, and the digests are `copy` values on the stack. `percent-encoding` names the bytes a set escapes; `std::percent::AsciiSet` names the bytes it keeps, as RFC 3986 does, and decoding a malformed `%` is an error where the crate passes it through.

**`std::path` is Rust's over bytes, and `glob` is in std.** `Path::new(b"src/main.rs")` is a `copy` view and `PathBuf` an owned path in any region, with Rust's Unix semantics exactly: `components()` collapses repeated `/`s and drops interior `.`s, `join` and `push` replace the path with an absolute argument, `parent`, `file_name`, `file_stem`, `extension`, `strip_prefix`, `starts_with` and `==` go by components. Arguments are `&[u8]` rather than `AsRef<Path>`, a `Path` implements `Display` itself (lossy, Rust's `p.display()`), and `set_extension` answers `false` for an extension holding `/` where Rust panics. It is all lexical: `std::fs` resolves a path only beneath a `Dir`, so there is no `canonicalize` or `exists`. Where a Rust program adds the `glob` crate, `std::glob` has its `Pattern`, `MatchOptions`, `escape` and `PatternError` (same positions and messages), matching bytes, a byte that is not UTF-8 one character; `glob_in(&dir, b"src/**/*.rs")` walks beneath a `Dir` in the crate's order, `while let Some(p) = paths.next()` since a pull reads files, with no absolute patterns and, until std has file metadata, no dangling symbolic links reported.

**`flate2` is `std::compress`.** `GzEncoder`, `ZlibEncoder` and `DeflateEncoder`, each in `read`, `write` and `bufread`, are one `Compressor::new(Gzip, Level::DEFAULT)` (or `Zlib`, `Deflate`), whose `write_all`, `flush` and `finish` take the sink as a function; the decoders are one `Decompressor::new(Gzip)`, whose `read` and `fill` take the source as one, and which reads every member of a gzip file (`MultiGzDecoder`; `GzDecoder` stops at the first). A whole buffer is `compress(Gzip, b)` and `decompress(Gzip, &z, max)`, where `max` is not optional: a kilobyte can stand for a megabyte.

**`serde` and `serde_json` are `std::codec` and `std::json`.** `#[derive(Serialize, Deserialize)]` is `impl Encode for T = DeriveEncode;` and `impl Decode for T = DeriveDecode;`; `serde_json::Value` is `std::json::Json`, with `Map` a `BTreeMap<String, Json>` (serde_json without `preserve_order`), and `from_str::<Value>(s)`, `to_string(&v)`, `to_string_pretty(&v)`, `to_value(&x)`, `from_value(&v)`, `v.pointer("/a/0")` and `v["key"]` are `from_slice(b)`, `to_string(&v)`, `to_string_pretty(&v)`, `to_value(&x)`, `from_value(&v)`, `v.pointer(b"/a/0")` and `v.get(b"key")` (an `Option`, where indexing a missing key gives `Null`), writing and wording errors byte for byte as serde_json 1.0.154 does. `from_slice`'s error, a `std::json::SyntaxError`, owns nothing, so `from_slice(b).expect("…")` and `.ok()` take it; `from_value`'s, a `std::json::Error`, owns its message, which `Result::expect` cannot drop: match it, pass it on with `?`, which makes an `Error` of a `SyntaxError` too, or in a test take it with `assert_ok`. `std::codec::from_json::<T>` reads a typed value straight from text, faster than `from_slice` then `from_value`, with codec's own error texts.

**`regex` is `std::regex`, and a search is handed its cache.** Weir's std has the `regex` crate's `regex::bytes::Regex`, its syntax and error messages word for word (the error is a `copy` value of kind and place, whose `Display` is one line; `e.show(pattern)` is the crate's message, the pattern quoted): `let re = Regex::new(b"(?<y>[0-9]{4})-(?<m>[0-9]{2})")?; let cache = re.cache();` then `re.is_match(&mut cache, hay)`, `re.find(&mut cache, hay)`, `re.captures_read(&mut cache, &mut locs, hay)` and `re.replace_all(&mut cache, hay, b"$m/$y", &mut out)`, as regex-automata's `meta::Regex` and `Cache` are used: the lazy DFA's states live in the `Cache` rather than in a pool behind `&self`, and a search allocates nothing. The `Regex` is never written after `new`, so threads share one by `&`, each with a cache of its own. `find_iter`, `captures_iter` and `split` are cursors that hold no borrow, pulled with the regex, the cache and the haystack: `let it = Matches::new(); while let Some(m) = it.next(&re, &mut cache, hay) { … }`. The pattern is bytes and must be UTF-8 (a Rust pattern is a `&str`).

**`toml` and `toml_edit` are `std::toml`.** `parse(text)` is `toml::from_str::<toml::Table>`: the same TOML 1.1, the same first error, a `copy` value whose `Display` is one line and whose `e.show(text)` is the crate's (`TOML parse error at line 2, column 5`, the line, a caret), and every value and key keeps its byte `Span`, so a typed reader reports `missing field` or `invalid type` where serde would, through `ReadError::new(message, Some(span), text)`. A `Table` keeps the text's order (as `toml`'s `preserve_order` does) and `to_string_pretty` writes it sorted, as the default `BTreeMap` table is. `Document::parse(text)` then `doc.insert(key, &value)` is `toml_edit`'s root `DocumentMut::insert`; it leaves `\r\n` line ends and a byte-order mark as they were, which `toml_edit` rewrites. There is no serde: read the `Value` tree.

**Random numbers come from a `Random` in the row, and std has a generator.** Rust's std has no generator and the `rand` crate's API has changed on most major versions; Weir's randomness is the effect `std::rand::Random`, whose one operation, `Random.next()`, answers 64 uniform bits (`rng.next_u64()`); the functions over it are std's: `below(n)` (`rng.gen_range(0..n)`, with no bias), `range(lo, hi)` for every integer type, `next_f64()` (`rng.gen::<f64>()`), `chance(p)` (`gen_bool`), `coin()`, `fill(&mut b)`, `shuffle(&mut v)`, `choose(&v[..])`. The caller installs the source: `with XoshiroRandom(Xoshiro::seed(42)) { … }` is xoshiro256++ seeded through SplitMix64, whose `Xoshiro::next_u64` answers the reference implementation's outputs (not cryptographic), and `with OsRandom([0u8; 256], 0) { … }` is `OsRng`. A seed's sequence is part of the contract: each function says how many draws it spends.

**`byteorder` and `bytes::Buf` are `std::wire`, and a short read is a value.** `put_u32_le(&mut out, v)`, `put_u64_be`, the signed and float twins, LEB128 `put_varint`, zigzag `put_zigzag` and signed LEB128 `put_sleb128`, and a varint-length-prefixed `put_bytes` append to a `Buf<u8>` in any region, as `BufMut::put_u32_le` does. `let c = Cursor::new(b);` then `c.get_u32_le()` reads one back and moves past it; where `bytes::Buf::get_u32_le` and `byteorder`'s `read_u32` panic on too few bytes, so each field wants a `remaining()` test first, here a fixed width answers `None` and a varint or string `Err(Short)`, the cursor unmoved, and `?` carries it. A varint past 64 bits is `Overflow`, one with a redundant last zero byte `Overlong` (protobuf accepts those). `c.take(n)` and `c.get_bytes()` answer views of the input, no copy, and several live together.

**`TcpListener` and `TcpStream` are `Listener` and `Socket`, and `write_all` and `read_exact` on a socket are `send_all` and `recv_exact`.** `Listener::bind(addr, backlog)` and `l.accept(None)` make a `Socket`, as does `Socket::connect(addr, None)`; addresses are `std::ip`'s, `SocketAddr` one struct with `ip` and `port` for both families; each owns its descriptor and closes it when dropped, as Rust's do, and a socket moved into a task, `spawn(move(s) || serve(s))`, is closed however the task ends, a task cancelled before it starts included. `s.fd()` lends the descriptor to a device op, `s.into_fd()` gives it away, as Rust's `into_raw_fd` does, and `Socket::from_fd(fd)` takes one over. `s.send_all(b, None)` and `s.recv_exact(&mut b, None)` loop over short counts and answer `Ok(())`, the failed op's kind, `WriteZero` when a send moves nothing, or `UnexpectedEof` when the peer closes mid-message, as Rust's `Write::write_all` and `Read::read_exact` do. There is no `Read`/`Write` trait over sockets and files: a function over either takes a closure (`std::io`, above). An address is `SocketAddr::parse(b"127.0.0.1:8080")`, an `Option<SocketAddr>` as strict as Rust's `"…".parse::<SocketAddr>()` (no octet's leading zero, no whitespace), and `f"{addr}"` writes it back. `TcpStream::shutdown(Shutdown::Write)`, `local_addr` and `peer_addr` are `s.shutdown(Shutdown::Write)`, `s.local_addr()` and `s.peer_addr()`, and `Listener::bind(SocketAddr::loopback(0), 16)` binds a port the system picks, as `TcpListener::bind("127.0.0.1:0")` does. Rust's `set_read_timeout` limits each read, so a peer that sends a byte at a time is never late; here each operation that waits takes the instant it ends at, `s.recv_exact(&mut head, until)` with `let until = Some(Instant::after(limit));`, one instant for as many operations as should share it, `None` for no limit, and `Err(TimedOut)` when it comes. `set_nodelay` is Rust's, `TcpStream::connect((name, port))` is `Socket::connect_host(name, port, until)`, and `UdpSocket::recv_from` says when a datagram was cut, which Rust's does not.

**Arguments are bytes; `clap` is `std::cli`.** `std::env::args()` answers every argument as a `Buf<u8>`, which never panics, where Rust's `env::args()` panics on an argument that is not UTF-8 (the regret `args_os` fixed); `env::arg_string(i)` is the checked text, an `Err` for such bytes, and `var_or(name, default)` reads a variable with a default. `env::vars()` lists every variable as a pair of `Buf<u8>`s, Rust's `vars_os` (its `vars` panics on bytes that are not UTF-8), and `env::program()` is `argv[0]`, `None` when the program was started without one. Where a Rust program derives `clap::Parser`, a struct has `impl Args for Options = DeriveArgs;` and `impl Options for …` answering a table of `opt("jobs", "N", "run N jobs at once").short('j')` lines, since a field takes no attribute; `Bool`, `Option<T>` and `Buf<T>` mean what `bool`, `Option<T>` and `Vec<T>` do there, a default is the line's (`.or("1")`), `ValueEnum` is `DeriveChoice`, `Subcommand` is `DeriveCommands`, and `Options::parse()` is `from_env("name", "what it does")`, whose row says it may end the run (`Exit`). Beneath it `std::args::Parser` is lexopt's loop: `while let Some(arg) = p.next()? { … }` over `Short(c)`, `Long(name)` and `Value(bytes)`, `p.value()` (or `value_usize`, `value_string`, `value_with(f)`) for an option's value, `arg.is('j', "jobs")` for both spellings, and `arg.unexpected()` for the error; each `Error` prints the conventional message (`missing value for --jobs`). `std::cli::help(usage, &OPTS)` writes the table of a program that uses the loop. `parse_arg_or(0, parse_int, 4)` is the one-line positional argument with a default.

**`std::process::Command` is `std::command::Command`.** `let cc = path.find(b"cc")?; let out = Command::new(b"cc").arg(b"-c").output(&cc, &dir, 1 << 20, deadline)?` is `Command::new("cc").arg("-c").output()?` with what Rust's leaves out: a bound on the bytes kept, past which the output is read and dropped and `out.cut` says so, and an instant past which the program is killed and the answer is `TimedOut`. The program and the directory it works in are an open file and a `Dir`, not paths, so what was checked is what runs. `arg` and its like take the `Command` and answer it, so a loop writes `c = c.arg(a)`. The child has no variable but those `var` adds; `.inherit_vars(&[])` is Rust's default. `path` is the `SearchPath` that `main` asked for once, `search_path()?`: the absolute directories of `PATH`, to find programs in and nothing else. A dropped `Child` is killed and waited for, where Rust's runs on and is a zombie once it ends. `child.next(&mut b, deadline)` answers whichever comes first of output, errors and the end, so nobody writes a thread per pipe.

**`log` is the effect `std::log::Log`, chosen by the caller.** `info(f"listening on {addr}")`, `warn`, `error`, `debug`, `trace` and `log(level, target, &x)` need `Log` in the row, not a global logger set once per process, so a library's logging shows in its signature, each test installs its own handler (`Capture(&mut out, Info)` keeps the lines in a buffer), `Discard` silences a library, `Filter(max, prefix)` narrows what reaches the handler around it, and `ToStderr(Info)` is `env_logger`'s line. A message is formatted only when the handler says its level is enabled, into a buffer on the stack, so logging needs no `Alloc`. `tracing`'s fields are a slice beside the message, `info_with("served", &[field("status", status), text("path", path)])`: each value reaches the handler typed and unformatted. A value that has only a `Display`, `tracing`'s `%e`, goes into the message.

## Ownership

**Four destruction kinds, where Rust has `Copy`, `Drop` and nothing.** A type's declaration says how its values end (lessons 7 and 8):

| kind | written | at the end of its scope | Rust's nearest |
|---|---|---|---|
| copyable | `struct P: copy` | nothing to do; uses copy it | `Copy` |
| forgettable | `struct S: forget` | dropped, and `forget s` may skip that | a type with no `Drop`, under `mem::forget` |
| destructible (the default) | `struct C {} drop { … }` | its destructor runs, on unwinding too | `Drop` |
| linear | `struct T: linear` | an error: it must be consumed by name (a function that takes it, or `discard t` in `T`'s own module) | none |
| destructible, given away by its module | `let C { f } = c;` in the file declaring `C` | nothing: its destructor does not run, and each field moved out keeps what it owes | `ManuallyDrop` with `ptr::read`, or `mem::forget`, which E0509's refusal of the pattern leaves |

`mem::forget` is safe and global in Rust, a regret: RFC 1066 made it safe after the Leakpocalypse (a `thread::scoped` guard leaked by an `Rc` cycle let a thread outlive its borrows), so no Rust type may rely on its destructor running, and a type giving away what it owns forgets itself (`OwnedFd::into_raw_fd` calls `mem::forget(self)`) or moves its fields out of a `ManuallyDrop` with an `unsafe` read. Weir takes the fix: `forget` needs a `forget` type (R-Forget), and only a type's own module skips its destructor, by taking a value apart (core.md W-Move clause 3), as `Socket::into_fd` does; elsewhere that pattern is `error[S-Match]`, naming the type's consuming methods.

`forget` on a default type is `error[R-Forget]`, and a linear value left at the end of a scope is `error[R-Linear]`. Drops are implicit, as in Rust, at a scope's end, when a place is assigned over (a local, a field, `*r = v`, an element), and for a handler's own fields where its `with` ends. A drop that frees needs `Free` or `Alloc` in the row of the function or handler it is in. Only a `linear` old value is not dropped by an assignment: `replace(&mut h.t, t)` hands it back to be consumed. `destroy x` is written to end a value before its scope does, and inside `unsafe`, where nothing is implicit.

```weir
let a = Conn {};
let b = Conn {};
destroy a;               // trace: conn closed
event("end of main");    // then `b` is dropped where `main` ends
```

**A pattern on a borrow reaches through a `Box`.** With `e: &Expr` and `Neg(Box<Expr>)`, `match e { Neg(Neg(inner)) => … }` is one pattern where Rust needs a nested `match &**b`; `inner` is a `&Box<Expr>`. By value it stops at the box, as Rust's does.

**A box's value moves out with `Box::into_inner(b)`, not `*b`.** Rust's `let n = *b;` on an owned `Box<Node>` moves the node out and frees the box; in Weir `*b` reads through the box and only copies, so it is `error[W-Move]` for a type that is not `copy`. `Box::into_inner(b)` takes the box by value, answers its `Node` and frees the block, the node's destructor not run (docs/research/unbox.md): no `clone()` of the payload, no placeholder swapped in with `replace`. Its `Free` comes from the row, as dropping `b` would take it.

**Disjoint fields are followed through loops and calls, not through closures.** Rust 2021's closure captures `self.seen` alone, so `self.bag.iter().for_each(|x| self.seen.add(x))` borrows two fields. Weir refuses a closure that writes one field in a call given another (R-Loan), after `let Self { bag, seen, .. } = self;` too, and `let l = &mut self.rows[i]; l.a.extend_from_slice(&l.b)` with it. It takes what Rust takes of the rest, `for x in &self.bag { self.seen.add(x) }` and `join(&self.bag, &mut self.seen)`, and one thing more: `for x in &self.bag { self.note(x) }`, where the method `note` writes other fields than `bag`, which is E0502 in Rust. For the closure write the loop, or a function given the two fields (docs/idioms.md §38). A field moves out of a struct by a pattern, `let Lexer { tokens, .. } = lexer;`, not by `lexer.tokens`.

**A graph is a table and its indices, as with `slab` or `petgraph`.** `Rc<RefCell<Node>>` with `Weak` parents can be written, `Rc<Mutex<Node>>`, but there is no `Weak`, so a cycle is never freed. `std::id::Table<NodeId, Node>` owns the nodes, `impl Id for NodeId = DeriveId;` makes the index a type of its own, and a link is a `NodeId`, which borrows nothing (docs/idioms.md §39).

**A generic `T` may need a `drops` bound.** Destroying a value can take a capability: freeing a `Buf` takes `Free`. A generic function that may destroy a `T` says where that capability comes from: `T: drops {Alloc}` names the `Alloc` in its own row. Without it, a call with a `T` that owns memory is ``error[R-TypeBound]: destroying `Buf<u8> in heap` runs the drop glue of `Buf`, which needs `Free in heap`, which `T`'s `drops` bound on `keep_last` does not supply``; an `Int` would pass. `Option::unwrap_or` is such a function, with no bound so that `o.unwrap_or(0)` needs no `Alloc`: Rust's `o.unwrap_or(String::new())` is that error, and is written `o.unwrap_or_else(|| String::new())`, as clippy's `or_fun_call` would have it anyway. `m.get(&k).copied()` and `.cloned()` are Rust's.

```weir
fn keep_last<T: drops {Alloc}>(v: &mut Buf<T>, x: T) with Alloc {
    v.clear();
    v.push(x)
}
```

**`Vec`'s and `VecDeque`'s methods work for a buffer in any region.** A `Buf<T> in heap` or `in r`, held by code with only `Alloc in heap` or `Alloc in r` in its row, has every method a `Buf` in the caller's region has: `clone`, `extend_from_slice`, `into_iter`, `retain`, `dedup`, `append`, `resize_with`, `shrink_to_fit`, and a `Deque<T> in r` its pushes, `insert`, `remove` and `retain`; a struct deriving `Clone` clones into the region its value is in. One exception: `resize(n, x)` clones `x`, and a clone at a type parameter serves only the caller's region, so it is `with Alloc` alone; `resize_with(n, || …)` serves any. What Rust has and std lacks: `drain(range)`, `splice`, and `VecDeque`'s `as_slices` and `make_contiguous` (the ring is `Buf<Option<T>>`, so a view of it would let a caller empty a live slot; `shrink_to_fit` makes it contiguous inside). `sort_by_key` takes a key that is a value; a key that borrows the element (`|p| &p.name`, which Rust refuses too) is `sort_by`'s. `truncate` and `clear` of a `Buf<u8>`, or of any element whose drop does nothing, compile to one store of the length natively.

**Slice methods are `std::slice`'s, on a slice, an array and a `Buf` alike.** As Rust's `[T]` methods reach `[T; N]` and `Vec<T>`, `s.m(args)` on any of the three calls `std::slice::m` on its view when `Buf` has no method `m` of its own: `v.sort()`, `a.sort_unstable_by_key(|x| *x % 10)`, `s.reverse()`, `v.binary_search(&x)`, `v.partition_point(|x| *x < 5)`, `s.split_at_mut(mid)`, `v.chunks(4)`, `v.windows(2)`, `v[2..].fill(0)`, `parts.concat()`, `parts.join(&[0])`. `sort_by(|a, b| b.cmp(a))`, `sort_unstable_by`, `select_nth_unstable_by` and `binary_search_by` take a closure that answers an `Order`, Rust's `Ordering`. `sort` is a stable in-place merge sort that allocates nothing (O(n log² n) moves), where Rust's allocates half the slice: `sort_with_scratch(&mut room)` takes that room from a `Buf` you keep; `sort_unstable` an introsort, O(n log n) on every input. A function whose argument must be in bounds (`split_at(mid)`, `swap(i, j)`, `rotate_left(k)`, `select_nth_unstable(k)`, `chunks(n)` with `n > 0`) requires the fact, or under `Panic` is its `_checked` twin, which panics as Rust's does. `s.get(a..b)` is `s.get_range(a, b)`, and `split_at_checked` is `try_split_at`: in Weir's std `_checked` panics and `try_` or `get` answers. Two differences: `select_nth_unstable` answers the `&mut` element, not the three-part split (a result declares one origin); and `let (l, r) = s.split_at_mut(mid)` is refused, `let p = s.split_at_mut(mid)` then `p.0`, `p.1` is not.

**Iterating backward is `rev()`, and consumers borrow.** `std::iter::DoubleEndedIterator` (`next_back`, `rev`, `rfind`, `nth_back`, `rfold`) is implemented by the ranges' iterators, the `iter()` of a slice, an array, a `Buf` and a `Deque`, a slice's `chunks`, `chunks_exact` and `windows`, and the adapters that keep order (`map`, `copied`, `filter`, `filter_map`, `inspect`, `chain`, `rev`, and `enumerate` and `zip` over `ExactSizeIterator`s), so `for i in (0..n).iter().rev()` counts down, `for i in (0..n).iter().step_by(k)` steps, and `v.iter().enumerate().rev()` numbers from the front. A range is a value, not an iterator (Rust's regret `Range: Iterator`, fixed by RFC 3550), so Rust's `(0..n).rev()` or `(0..n).step_by(k)` is ``error[S-Cap]``, whose fix writes the `iter()`. `ExactSizeIterator::len` answers what is left. `it.rposition(p)` is the function `std::iter::rposition`, which a method of no type nor trait on an `Iterator` reaches: a provided method would need `where Self: ExactSizeIterator + DoubleEndedIterator`, which Weir's provided methods cannot write. `it.last()` pulls every item; `it.next_back()` is the O(1) last. Every consumer (`count`, `fold`, `sum`, `collect`, `find`, …) takes `&mut self`, where several of Rust's take `self`, so an owning iterator (`v.into_iter()`) is dropped by its caller, under its caller's `Free`. `collect()` answers a `Buf` in any region (`let v: Buf<String> in ar = it.collect()`), of any items. Also as in Rust: `filter_map`, `flat_map`, `flatten`, `peekable` (`peek` of `forget` items), `scan`, `inspect`, `map_while`, `fuse`, `cloned`, `reduce`, `product`, `min_by`, `max_by`, `min_by_key`, `max_by_key`, `find_map`, `try_fold`, `partition`, `unzip` and `try_collect` (functions of `std::iter` too, reached the same way), `eq`, `cmp`, `is_sorted`. `fold`'s, `try_fold`'s, `reduce`'s and `scan`'s closures step their accumulator in place (`|acc, x| { *acc = *acc + x }`), and `try_fold`'s answers `Ok(())` or the `Err` that stops it, so `?` works in it (`|acc, d| { *acc = acc.checked_mul(10).ok_or(e)?; Ok(()) }`); a step written as Rust's, answering the next accumulator, is ``error[S-Type]`` naming this shape. For a fold that can fail, the `for` loop with `?` is as short and stays the idiom: `for d in v.iter() { r = r.checked_mul(10)?.checked_add(*d)? }`. Not yet: `cycle`, and `rev()` of `chars()`.

**`sum()` traps on overflow in every build; `wrapping_sum()` wraps.** Rust's `Iterator::sum` and `product` follow its `+`: they panic on overflow in a debug build and wrap in a release build, so one program gives two answers. Weir says which in the name: `sum()` and `product()` halt with "integer overflow" in every build, as `+` and `*` do, so a function calling one has `Panic` in its row; `wrapping_sum()` and `wrapping_product()` are the `+%` and `*%` forms, for a checksum or a hash. std has no `checked_sum`; a total the caller handles is a loop over `Sum::checked_plus`, the generic `checked_add`, about ten lines (`checked_sum` in tutorial lesson 23). `Sum` and `Product` are implemented for the integer types, and for a type of your own by its three operations (`zero`, `checked_plus`, `wrapping_plus`; `one`, `checked_times`, `wrapping_times`), not for the floats, so a float total is a `fold`, whose `+` neither traps nor wraps. Rust's `impl Sum<&u64> for u64` has no twin, so `s.iter().sum()` over a set of `u64` is `s.iter().copied().sum()`.

**`BTreeMap` and `BTreeSet` are `std::btree`'s, in any region.** They keep their keys in `Ord` order and have Rust's methods by Rust's names: `insert` (which keeps the stored key, as Rust's does), `get`, `get_mut`, `remove`, `remove_entry`, `first_key_value`, `pop_first`, `retain`, `extend`, `iter` with `(&K, &V)` items, `keys`, `values`, `iter_mut` (a lending cursor, as `HashMap`'s), `append`, `split_off`, and the set's `union`, `intersection`, `difference`, `is_subset` and `is_disjoint`, ordered merges. A range takes two bounds, since there is no `RangeBounds`: Rust's `m.range(a..b)` is `m.range(Included(&a), Excluded(&b))`, and `..=b` is `(Unbounded, Included(&b))`. A range whose start lies past its end is empty, where Rust's `range` panics. What Rust has and std lacks: the `entry` API and the cursors (the entry at or before `k` is `m.range(Unbounded, Included(&k)).next_back()`), and `extract_if` (`pop_first_if` in a loop takes the entries due, `retain` drops).

**Lifetimes are not written.** A struct that holds a borrow takes no lifetime parameter, and the checker follows each borrow to the place it came from: returning a `View { of: &p }` of a local `p` is `error[R-Escape]`. A function's borrowed result is taken to borrow from every borrow argument; `&{x} T` narrows it to parameter `x`, which is all the annotation there is. What a type does carry is where its storage lives: `Box<T> in r` is a box in region `r` (lesson 11).

```weir
struct View {
    of: &Pair,
}

fn left(x: &Int, _y: &Int) -> &{x} Int {
    x
}
```

With a plain `-> &Int`, writing the variable behind `y` while the result is live is `error[R-Loan]`; with `&{x}` it is accepted.

**`&` and `&mut` exclude each other both ways, as in Rust.** An `&mut` or a write ends the shared borrows taken before it, and a shared borrow ends a live `&mut` of the same place unless it is taken through that `&mut`: `let m = &mut p; let r = &p.b; m.b = 5` is ``error[R-Loan]: `m` holds the `&mut p` borrow, which the shared borrow `&p.b` ended``; take `&p.b` after `m`'s last use, or borrow through it (`&m.b`). Rust's E0502 over a method's receiver, `let v = table.get(&key); table.insert("b", 2);` then a use of `v`, is R-Loan at that use, naming both borrows by their calls as written (`` `v` holds the shared loan of `table` that `table.get(&key)` takes, ended by the call `table.insert("b", 2)` ``) with a note at each call. A call ends what its footprint writes through its `&mut` operands. This is Rust's NLL rule (RFC 2094); Weir differs from it in three places. A local or a field read by value takes no borrow, so `let m = &mut n; let x = n; *m = 5` is accepted where Rust refuses the read (E0503; an index `a[i]` or a `&self` method does borrow). Every `&mut` operand of a call is two-phase, not only an autoref receiver, so `g(&mut n, f(&n))` checks as `v.push(v.len())` does (Rust: E0502). A handle's payload (an `Rc`'s, a pool node, handler state under a `shared` receiver) is not frozen by a shared borrow, since every copy of the handle may write it in place, as a `Cell` is written through `&` (R-Loan clause 17). The first two are kept on purpose: no program the checker accepts needs either refused to keep a monitor quiet (design decision 86). This program prints `outcome: value 7`:

```weir
fn f(r: &Int) -> Int {
    *r +% 1
}

fn g(m: &mut Int, v: Int) {
    *m = v;
}

fn main() -> Int {
    let n = 1;
    let m = &mut n;
    let x = n;
    *m = 5;
    g(&mut n, f(&n));
    x +% n
}
```

**Copying an `&mut` reborrows it, as Rust's implicit reborrow does.** An `&mut` is a copyable value: `let b = a;`, or handing `a` to a call, a struct or a closure, leaves `a` usable, and the copy is the reborrow `&mut *a`. So a write through `a` ends `b` and every borrow taken through `b` (design decision 86), for an `&mut` parameter as for a local, and so does a copy of a `copy` struct holding `&mut`s:

```weir
fn main() -> Int {
    let n = 1;
    let a = &mut n;
    let b = a;
    *a = 2;
    *b
}
```

is ``error[R-Loan]: `b` holds the exclusive loan `&mut *a`, ended by the write to `*a` `` (Rust: E0506); use `b` before going back to `a`. A call that uses one `&mut` again inside a later argument, `put(b, put(b, 1))` with `fn put(b: &mut Int, v: Int) -> Int`, is taken, where Rust takes it of a method's receiver at most and then only to read (E0499): the inner call runs before the outer one takes its loan (docs/surface.md §5 "Order").

**`&v` of a `Buf<T>` is a `&[T]` where one is expected, as `&Vec<T>` is in Rust.** `sum(&v)` with `fn sum(xs: &[Int])`, `fill(&mut v)` with `fn fill(xs: &mut [u8])`, and `sum(b)` with `b: &Buf<Int>` or `b: &mut Buf<Int>` pass the buffer's whole view, borrowing it as `&v[..]` does, at a call, a `let` with a written type, a field, a `return` and a body's tail; `&[T; N]` converts the same way. As in Rust a bare `v` is never borrowed for you, and a shared `&v` is never a `&mut [T]`.

**A call weakens `&mut T` and `&Box<T>` to the `&T` it declares, as Rust's reborrow and deref coercions do there.** `size(m)` with `m: &mut HashMap<K, V>` and `fn size(m: &HashMap<K, V>)` passes `&*m`; `eval(a)` with `a: &Box<Expr>` and `fn eval(e: &Expr)` passes `&**a`, and `eval(&b)` with `b: Box<Expr>` passes `&*b`; an `&mut Box<T>` given to `&mut T` passes `&mut **x`. It holds for every call, a method's arguments, an operation's and a closure's included, and nowhere else: `let s: &HashMap<K, V> = m;`, a `return` and a struct field are ``error[W-Type]``, whose fix writes `&*m`. What stays as written: a parameter that is a bare type parameter `T` takes the argument's own type (`&mut X` makes `T = &mut X`, as in Rust); `&T` over a type parameter weakens `&mut` but never looks inside a `Box` (`&Box<X>` makes `T = Box<X>`, even where another argument fixed `T`, which Rust would coerce to); an `&Rc<T>` is not dereferenced to `&T` (surface.md §8); an `&Buf<T>` where a view is expected is its slice (above).

**Below a shared path an `&mut` is a shared borrow, as under Rust's `&&mut T`.** Every copy of an `Rc`, `Ref` or `Gen` reaches its payload, so an `&mut` held there (or in a `shared` handler's state, or reached through an `&T` or `Arc`) is no longer unique, and Weir treats it as Rust treats the `&mut` behind a `&&mut T`: it reads, and that is all (W-Type clause 15). Four things are ``error[W-Type]``, each with its rewrite (reference.md §2.5):

- writing through it, `*held.total = 41` with `held: Rc<Holder>`, or `*self.m = 5` in a `shared` clause: keep the value itself in the payload and write it in place (`h.count = e`), write through an `&mut` kept outside the handle, or drop `shared` from the handler, whose state is then its own;
- copying it out, `let m = held.total` (or by `*`, `array_get`, `gen_get`), or a value holding it in its own fields, a `Box` or another `&mut`: reborrow it, `&*held.total` (an `&Rc<Holder>` or a `Ref` copies out freely);
- making an `&mut` into a handle's storage, `bump(&mut again.count)` with `again: Rc<Hit>`, or `&mut self.m` of such a field in a `shared` clause: hand the callee the handle, `bump(&again)` with `fn bump(h: &Rc<Hit>)`, not an `&mut` into it, and assign or `replace` in place. On an array in a handle, `a[i] = x` and `a[i] += x` store in place, but `a[i].f = x` borrows the element `&mut`: copy the element out, change it and store it back.
- replacing an owner there, `replace(&mut c.cur, b)` with `cur: Box<Int>` in an `Rc` payload (or an inner `Rc`, a `dyn` box, a `Vec`), or handing `&mut self.bx` to a callee in a `shared` clause: Rust gives no `&mut` into an `Rc` at all, and Weir's payload is a `Cell` for values that own nothing. Write `Rc<Mutex<Box<Int>>>` and change it in `with_lock`, as Rust's `Rc<RefCell<…>>`, keep the value inline, or drop `shared`. A borrow into the owner (`fn peek(&self) -> &Int`) stays allowed (W-Type clause 21).

An `&mut` reached through `&mut`, `Box` and owned locals, an exclusive handler's state, or a `Mutex` payload inside `with_lock`'s callback is as exclusive as in Rust.

**A `shared` handler's `mut` field is a `Cell`.** Every operation of a `shared` handler may write its `mut` fields in place, so its clauses read such a field by copy and write it by assignment or `replace`, as Rust reads a `Cell<T>` with `get` and changes it with `set` and `replace`, and never borrow it (design decision 87). A clause that lends one:

```weir
effect Counter {
    fn twice() -> Int;
    fn bump();
}

handler Count(mut n: Int): shared for Counter {
    fn twice() {
        let r = &self.n;
        *r +% *r
    }
    fn bump() {
        self.n +%= 1
    }
}
```

is ``error[R-SharedState]: this borrows `self.n`, a `mut` field of a `shared` receiver's state, which every clause of the instance may write in place: read it by copy and write it by assignment or `replace`, or declare it without `mut` or the receiver exclusive`` at `&self.n`. Read the value, `self.n +% self.n`, as `Cell::get` does; lend only fields not declared `mut`, which nothing writes; or lend the field inward to a callback, as the next paragraph says. A `struct` field changes as a `Cell<Span>` does: copy it out, change the copy, store it back (docs/idioms.md §13). `finally` borrows its `mut` fields freely: it is no operation.

**Where a Rust method returns a borrow into `self`, a handler's operation lends inward.** A `&mut self` method returning `&mut` or `&` into `self` is ordinary Rust; an operation answering `&*self.h` over a field `h: &mut Int`, or `&self.n` of a `mut` field, is ``error[R-HandOut]`` at its clause: the handler's state can be written by its other operations or its `finally` while the borrow is out, and through an `&mut` the code performing the operation could store a borrow that dies before the handler. The operation takes a callback instead and hands it the borrow, `peek(f: fn(&Int) -> Int)` answering `f(self.h)`, as Rust's `LocalKey::with` or a `RefCell` borrow scoped to a closure; or it returns a copy. A field nothing writes (not `mut`, no cell or `&mut` in its type) is lent by `&`, and a handler that only reads holds `&T`, whose borrow outlives the `with` (docs/idioms.md §11).

**`&*rc` borrows `rc`, as in Rust.** While a borrow into an `Rc` or `Arc` payload lives, the place holding the handle it went through is not replaced, reassigned or handed `&mut`: ``error[R-Loan]: `s` holds the shared loan `&*c`, ended by `&mut c` `` (design decision 85). Borrow through a clone that stays (`let d = rc_clone(&c); let s = &*d;`). Unlike Rust, the payload stays writable in place beside the borrow (it is a `Cell` for what owns nothing), and a `Ref` or `Gen` copy lends nothing, its target living with its region.

## Closures, tasks and threads

**Three closure types, by how long the closure lives.** A `fn(…)` parameter borrows a closure for the call and lists the effects it may perform, which the caller's scope supplies. A type parameter `F: Fn(A) -> R` takes it by value as a struct, called `f(x)` as in Rust (the bound's method `call`, which takes `f` by `&mut`). `Box<dyn Fn(A) -> R>` boxes it (lessons 16 and 23), and holds no borrow, as Rust's `'static` default; a box whose closure captures a reference is written `Box<dyn Fn(A) -> R + &>`, Rust's `+ '_` (Weir writes no lifetime names). A boxed closure that writes what it captured is `Box<dyn FnMut(A) -> R>`, as in Rust; a type parameter's bound is `Fn` alone (`F: FnMut(A) -> R` is a parse error), since `call` takes `&mut self` there, and there is no `FnOnce`.

```weir
fn each(n: Int, f: fn(Int) with Panic) with Panic {
    for i in 0..n { f(i) }
}

fn apply<F: Fn(Int) -> Int>(f: F, x: Int) -> Int with F::E {
    f(x)
}

let boxed: Box<dyn Fn(Int) -> Int> = |x| x +% k;
```

**A callback that waits is a `fn(…)` parameter.** Rust's `F: Fn(&Path) -> io::Result<Vec<u8>>` may read a file, since a read there is any other call. In Weir nothing may wait under `F: Fn`, in your function or in an iterator's `map`: a closure that reads a file, sleeps or receives is R-Canon or R-Bound there. Write `read: fn(&[u8]) -> Result<Buf<u8>, ErrorKind>`, whose effects stay with the code that wrote the closure, or a `for` loop (docs/idioms.md §23). A method or a variant is no function value: Rust's `map(Vec::len)` and `map_err(Error::Io)` are `map(|v| v.len())` and `map_err(|e| Io(e))`; a function's name and a tuple struct's are.

**`return` and `?` in a closure leave the closure, as in Rust,** whichever of the three it is passed as: `v.iter().find_map(|w| { let n = parse(w).ok()?; Some(n * 2) })` returns `None` from the closure. The closure's result type is the one written after the bars or the one its bound or parameter type gives (`F: Fn(u32) -> Option<u32>`); where nothing fixes it (`map`'s closure, whose result is its own) write it, `|w| -> Option<u32> { … }`, which the error message names. `break` and `continue` never leave a closure (``error[W-Exit]``).

**A closure given to an iterator's `map` brings its own row, and generic code names it.** Iterator adapters take their closure the second way; each closure trait and `Iterator` declares an associated row `row E;` (decision 74), and a closure literal's row is the effects its body performs, `Panic` included when its arithmetic traps. So `xs.iter().map(|x| *x * 2).sum()` traps under the enclosing `Panic`, and a closure may log, allocate (`.map(|x| Box::new(x))`) or destroy an owned item (`xs.into_iter().map(|s| s.byte_len())`). The row is supplied where the iterator is pulled (the `for` loop or consumer), not where the closure is written, so a closure allocates with the `Alloc` of the code that pulls it, in that allocator's region; and a generic function that calls a closure or pulls an iterator writes its row, `with F::E` or `with I::E`, as Rust's signatures name associated types. A stored closure still names no capability by name. The combinators of `Option` and `Result` call their closure before returning, so they take it the first way, as a `fn(…)` parameter.

```weir
let doubled = xs.iter().map(|x| *x * 2).sum();
let trapping = o.map(|x| x * 2).unwrap_or(0);
```

**A task's result comes back through a `Join` its spawner declared.** `spawn(f)` takes a closure that returns `Unit` (`spawn(|| 3)` is a type error) and returns nothing. `std::task::Join<T>` is the `JoinHandle`: declare one before the executor's `with`, end the task's closure with `a.set(v)`, and `a.join()` waits for the value and takes it (lesson 15). Weir's executors are already Rust's `thread::scope` (RFC 3151): their `with` waits for every task, so a task borrows the spawner's frame, and the `Join` lives there, allocating nothing. So there is no `spawn` that answers a handle, as `tokio::spawn` does: the handle would need a cell outside the spawner's frame, allocated per task. Unlike tokio's `JoinHandle` there is no detached task and no `JoinError`: a spawned task is cancelled only by its executor's `stop()`, which cancels the joiner too, so `join` answers `T`, and an error is the task's to handle or to set as a `Result`; a scope's tasks, which its `cancel_scope()` may cancel, are joined by `race` (tokio's `select!` over handles that abort the losers) or `race_within`. Dropping an unjoined `Join` destroys its value; C++'s `std::thread` would have terminated. `T` must be `owned` and `portable`, may own memory (a `String`, a `Buf<u8>`: `T: drops {Free}`, so `set` has `Free` in its row), and is not `linear`. `futures::join_all` is `join_all(&js[..])`, the values in order in a `Buf`; `select_all` is `join_any(&js[..])`, the first value set and its index, the other tasks running on, since nothing cancels one task alone. A fixed number of branches on threads is `par`, in a handler.

```weir
let a: Join<Int> = Join::new();
let b: Join<Int> = Join::new();
with Pool(slots(), 2, atomic(false)) {
    spawn(|| a.set(fib(10)));
    spawn(|| b.set(fib(11)));
    total = b.join() + a.join()    // 144
};
```

**`thread::scope(|s| { s.spawn(…); … })` is `with Scope(open()) { fork(|| …); … }`.** `std::task::Scope` starts each `fork` as a task of the executor in scope, not a thread, and its `with` ends once they have, so they borrow the enclosing frame as scoped threads do, and a fork-join nested in another starts no thread. A function that forks into its caller's scope takes `Fork` in its row (`with Fork inside(x)`, naming what its tasks borrow) where Rust passes `&Scope<'scope, '_>`. An abort crossing the `with` waits for the tasks too, as a panic in `thread::scope`'s closure does (tutorial lesson 15).

**rayon's parallel iterators are the loops of `std::parallel`.** `par_iter_mut().enumerate().for_each(…)` is `for_each_mut(&mut v, |i, x| …)`, `par_chunks_mut(n)` is `for_each_chunk_mut(&mut v, n, |k, c| …)`, `(0..n).into_par_iter().map(f).collect()` is `map(n, f)`, and `fold(…).reduce(…)` is `fold(n, start, step, join)`, whose parts are cut by `n` alone, so a float sum has the same bits on any number of threads, which rayon's has not. There is no global thread pool: the function has `Parallel` in its row, its caller installs `Threaded(atomic(8))` or `Sequential`, and each loop starts its threads and joins them, so a loop has to be worth some 10 µs a thread. `rayon::join` has no twin: two calls that each take half of an `&mut` are two `fork`s in a `std::task::Scope`, or one `for_each_chunk_mut` where the halves are treated alike.

**`thread::scope` or rayon over files is `std::parallel::map` with a handler in the item.** Reading a file waits, and the `Fs` in a function's row may belong to an executor, so a parallel loop's item and a `Pool`'s task may not use it: each begins `with Blocking;` (`std::fs`), and the function has `Sys` in its row. N child processes at once are N tasks under a `Pool` of N threads, each with `with Blocking;` of `std::command` as well. Programs of both are in docs/idioms.md §35 and §36.

**Channels, semaphores and lazy cells are `std::sync` and `std::cell`.** `std::sync::Channel<T>` is `mpsc::sync_channel` with any number of receivers: `send` and `recv` wait, `try_send` and `try_recv` never (`TrySendError::Full(v)` or `Closed(v)`, the value handed back; `TryRecvError::Empty` or `Closed`), and its values may own memory (a `Channel<Buf<u8>>` of messages), those still queued destroyed with the channel. tokio's `Semaphore` is `std::sync::Semaphore` (`acquire_permit`, `try_acquire_permit`, `with_permit(f)`, and `acquire`, `try_acquire`, `release` with nothing held), its waiting tasks served oldest first; tokio's `SemaphorePermit` is `std::sync::Permit`, `linear` rather than dropped: `permit.release()` gives it back on every path that ends normally, which the checker requires, and an abort past it (a panic, a cancelled wait) or `?`'s error exit releases it, so a permit held across a wait is a `Permit`, since a closure taken as `F: Fn` cannot wait. `OnceLock::get_or_init` is `OnceCell::get_or_init`, whose callers that come while the initializer runs park as tasks rather than block a thread. There is no `select!` yet.

**`recv_timeout` is `recv_timeout`; tokio's `timeout(d, fut)` is not in std.** `ch.recv_timeout(d)` waits at most the `Duration` `d` and answers `Err(Timeout)` or `Err(Closed)` (`RecvTimeoutError`; Rust's `Disconnected` is `Closed`, since a channel here is closed, not left by its senders), and `notify.notified_timeout(d)` is a `Condvar::wait_timeout` that answers `false` when `d` passed; both rest on `Tasks.park_timeout(w, d)`, which an executor serves with a timer a wake completes early, so a value or a notification racing the deadline is never lost. tokio's `timeout` drops the future it wraps where it waits. Weir's cancel is a scope's: in `with Scope(open()) { … }`, `race_within(d, &js[..])` waits for the first `Join` its tasks set, `None` once `d` has passed, then cancels the scope's tasks, each at its next suspension (a task cancelled while parked runs on to its next wait, where the cancel lands); `cancel_scope()` cancels them with no deadline. There is no `timeout(d, || f())` over a call yet: a task cannot capture a callback whose own captures it cannot see (R-Spawn), so the call is forked as a task setting a `Join`.

**No `Send` or `Sync` traits.** Whether a type may cross threads is a property the checker computes, called *portable*: an `Rc` is not, an `Arc<T>` is when `T` is. The rule R-Spawn checks each closure handed to an executor as a task, which may run on another thread: what it captures must be portable, and it may not write what the code beside it can see (lesson 14). Rust's `Arc<Mutex<T>>` is often just a borrowed `Mutex<T>` or `Atomic<T>` here, since a scope's `with` outlives its tasks.

```weir
let shared = rc(1);
with Scope(open()) {
    fork(|| { … rc_clone(&shared) … })
};
```

``error[R-Spawn]: the child may start on another thread, and it captures non-portable `shared: Rc<Int> in heap```. With `arc` and `arc_clone` the program runs.

## Inline hints

**`#[inline]`, `#[inline(always)]`, `#[inline(never)]` and `#[cold]` are spelled as in Rust, and each is a hint.** They go before a function, a method (inherent, a trait's provided one, an impl's) or a handler's clause, and native code alone reads them: the program checks, runs and tests alike with or without them, and a hint is no part of an interface (design decision 95; idioms §30 says when to write one).

**Bare `#[inline]` means only "inline this more readily".** In Rust it also makes the body available to other crates; Weir compiles a program, std and its packages as one LLVM module, so every body is available everywhere and the attribute is LLVM's `inlinehint` alone. There is no `#[inline]` to add on a small `pub fn` for a dependent's sake.

**A misplaced hint is always an error, never a lint.** Rust refuses `#[inline]` on a struct but only warns of a second `#[inline]` or of one on a trait method with no body ("ignored on function prototypes"); Weir reports `error[S-Inline]` at the attribute, with the reason (`` `#[inline]` on a struct, which is no call ``), on an item that is no function, method or clause, on an `extern` or a `#[builtin]`, on a trait method with no body, or written twice. The rest of the program is still checked.

**No hint on a closure.** Rust accepts one only through attributes on expressions; Weir has none, and every closure is marked for inlining already.

**`#[inline(always)]` is bounded, and `-O0` drops every hint.** LLVM keeps a call to a function compiled with CPU features its caller lacks, or a recursive one (`weir build -O --remarks` lists them), and an `always` mark that would grow one function or the program past the build's budget, or that sits in a recursion through other code inlined at every call, is inlined as `#[inline]`, with a note on stderr; it is never a build error. rustc inlines an `#[inline(always)]` function even at `opt-level=0`; `weir build` without `-O` (and `weir test --native`) ignores every hint.

**A hint on a provided method is of the trait's body.** An impl that writes the method writes its own hint, as in Rust. `Iterator`'s provided methods are every iterator's (no impl of a trait with an associated row writes one). Nothing is lost by it in a loop over what passes a filter: Rust's `Filter` overrides `count` and `fold` so that no loop is left in the middle at each item, while `weir build -O` makes one loop of the pull and what consumes it, for a `for`, every consumer and an iterator of yours alike.

**No call-site form.** As in Rust, a hint is written on the function, never on a call: a caller cannot ask for one call of std's or a package's function to be inlined, and an `#[inline(always)]` wrapper of yours around the call inlines the wrapper, not the function it calls.

## Time

**The clock is a capability, and its unit is the nanosecond.** Rust's `Instant::now()` and `thread::sleep` reach the OS clock from anywhere; Weir's `Instant::now()` and `sleep(d)` (`std::time`) need `Clock` in the row, which an executor supplies (the device's monotonic clock) or a test (`std::sim::SimClock`, `world`'s virtual time), so a test of a timeout runs in no real time and the same way each run. An `Instant` means something only against the clock that made it, as in Rust; the type cannot say which (a capability is no type).

**`Duration` is signed.** Rust's `Duration` is unsigned, so `later - earlier` of two `Instant`s or `Duration`s panics or needs `checked_sub`/`saturating_sub` at every use, and Rust 1.60 made `Instant` subtraction saturate at zero because programs crashed on clock anomalies. Weir's is a signed `i64` of nanoseconds (about ±292 years, as Go's `time.Duration` and chrono's `TimeDelta`), with `MIN` equal to `-MAX`, so `a.duration_since(b)` is negative rather than a panic and `neg` and `abs` are total. There is no operator overloading: `a.saturating_add(b)`, `a.checked_mul(3)`, and `add`, `sub`, `mul` for the panicking forms Rust's operators are; `<` and `==` work, and so do `std::cmp::{min, max, clamp}`. `as_secs`, `as_millis` and `as_micros` truncate toward zero and answer `Int`; `subsec_nanos` carries the sign. `from_secs_f64` saturates (NaN is zero) where Rust's panics. `Display` is Go's text, `1.5s`, `250ms`, `2h3m4.5s`, and `Duration::parse` reads it back; `Debug` (`{d:?}`) is Rust's, `120s`, `1.000000001s`, and Rust's `{:.3?}` is `d.debug_rounded(3)`, since a hole takes no precision with `?`.

**`SystemTime` is `Timestamp`, in `std::calendar`, and `SystemTime::now()` needs `WallClock`.** `std::time` is what Rust's is, the clocks and their spans (`Clock`, `WallClock`, `Duration`, `Instant`), and the calendar is a module of its own, as Rust leaves it to chrono, jiff or time: `std::calendar::Timestamp` is seconds and nanoseconds since the Unix epoch in UTC, over every whole day of `i64` seconds; it subtracts to a signed `Duration` too, with no `SystemTimeError`. What Rust leaves to chrono or jiff is here, its time zones in `std::zone`: `Date`, `Time` and `DateTime` in UTC (`Date::new(2023, 2, 29)` is `None`), `weekday`, `day_of_year`, `is_leap_year`, RFC 3339 (`Display`, `Timestamp::parse_rfc3339`) and HTTP dates (`http_date()`, `Timestamp::parse_http_date(b, now)`, which takes the current moment for RFC 850's two-digit years). `Timestamp::now()` reads the wall clock, a capability as `Clock` is: `with SystemClock { … }` serves the host's (the root's `Sys`), and a test sets the date with `std::sim::SimWallClock(start)`, which moves with the `Clock` in scope.

```weir
let start = Instant::now();
sleep(Duration::from_millis(250));
let took = start.elapsed();                       // `250ms` under `SimClock`
let t = Timestamp::parse_rfc3339(b"2026-11-26T19:20:41.483+01:00")?;
let header = t.http_date();                       // Some(`Thu, 26 Nov 2026 18:20:41 GMT`)
```

## C libraries

**No `unsafe` call sites: an `extern` declares what C does, and the module is the review unit.** Rust declares C functions in an `unsafe extern "C"` block and calls them in `unsafe { … }`, so the trust is spread over every call site. Weir has no unsafe call: `extern "C" fn c_strlen(s: Str) -> usize link "strlen" { s.len() }` is called as any function, and what is trusted lives in the declaration, its types and its row, which a package may write only in a module its `weir.pkg` lists `unsafe` (S-Unsafe). The block after a pure extern is its *model*, Weir code that `weir run` runs in C's place, so the program means the same in the interpreter and in a `weir build` binary.

**A library with authority is a capability the root supplies, not an ambient call.** C that blocks, allocates or keeps state is declared with its row and no model, `extern "C" fn c_fclose(f: Ptr<u8> in foreign) -> i32 with {block} link "fclose";`, and only a `handler …: link for Stdio` calls it: the library is an ordinary effect, `Stdio`, whose operations are its calls. `main` names `Stdio` in its row as it names `Alloc`, and the root installs the `link` handler natively. Code that was not handed `Stdio` cannot reach `fclose` (Rust's `std::fs` regret, ambient I/O, is the thing avoided), and a `realtime` function handed it is rejected because `fclose` declares `block` (R-BoundSupply).

**Every program runs in the interpreter, because every foreign effect has a model.** Beside the `link` handler, a `handler …: model for Stdio` simulates the library, keeping its state behind the handles its operations return (a `FILE *` natively, a box of the model's under `weir run`). `weir run`, `weir explore` and the playground install it, and `weir explore` walks every answer it gives through `coin()`. A test installs the model, or a mock of its own, with `with`, as any handler. A Rust `-sys` crate is a dependency holding the externs and both handlers; its depender's `dep … with { … }` ceiling must list the foreign effect for a `pub fn`, a `drop` block or an impl naming it to load (R-Ceiling). Tutorial lesson 19 walks through one.

```weir
extern "C" fn c_fclose(f: Ptr<u8> in foreign) -> i32 with {block} link "fclose";

handler StdioLib: link for Stdio with Alloc in heap { … }    // the root's, natively
handler StdioSim: model for Stdio with Alloc in heap { … }   // the root's, in the interpreter

fn main() -> Int with Stdio { … }
```

**A callback is an `export`, not a function type.** Rust writes `extern "C" fn(usize) -> usize` as a type and hands a function to C as a value of it, and reaches one C hands back with a `transmute` from an address. Weir has no such type: `export "C" fn on_row(…)` is a function with a C symbol, `fn_addr(on_row)` is its address, a `Ptr<u8> in foreign`, and a C function at an address is called through an extern declared once with `link *p`, its signature and row where every other C function's are. An export cannot unwind into C, which Rust turns into an abort at run time: `Throw` in its row is refused (R-ExportRoot), so its body handles it and answers a value.

**A `cdylib` is `weir build --lib shared`, a `staticlib` `--lib static`.** Rust writes `#[unsafe(no_mangle)] pub extern "C" fn`, `crate-type` in a manifest, and gets the header from cbindgen; here `export "C" fn` is the same function a program exports to its own C code, and `--header` writes the prototypes. A slice crosses as itself, `v: &[f64]`, an address and a length to C, where Rust takes the two and calls `from_raw_parts` in `unsafe`; what C promises of them is in the header, not in a comment above each function. The row of an export says what the library asks of its process: with no `Stdout` in it, it cannot print there. What Rust boxes, `Box::into_raw`, for C to carry and give back, is a struct declared `export "C" struct`, which one export answers and others take: C gets a number, and one it uses after its end, or on two threads at once where one changes the value, ends in a report and not in a freed box (R-ExportHandle). A panic calls the host's `<name>_panic`, or reports and aborts; `catch_panic` stands where `catch_unwind` does. A symbol of libc's is refused, which is why `no_mangle` became `unsafe` in Rust. Two static libraries go into one program, since only the exports are left to collide, where two `staticlib`s bring two copies of `std` with one set of names.

**An `unsafe fn`'s body is safe code.** Rust let the whole body of an `unsafe fn` do what an `unsafe` block may, so the caller's promise and the body's own claims ran together; RFC 2585 split them, and edition 2024 warns (`unsafe_op_in_unsafe_fn`). In Weir they were never one: a call of an `unsafe fn` takes an `unsafe` block, and so does each raw operation in its body. A trait has no `unsafe` method, and an `unsafe fn` is no value a safe closure parameter can take.

**A `static` is an address, starts as zeros, and has no safe access.** Rust's `static mut X` is used as a place, so `&mut X` makes a reference no line asked for; `static_mut_refs` denies that in edition 2024 and `&raw mut X` is the way round. In Weir `static X: T;` declares the storage and `X` is a `Ptr<T> in foreign` from the start: `unsafe { ptr_mut(X) }` is the only way in. An `Atomic` is no exception, where Rust's `static N: AtomicU32` is shared by any function without its signature saying so: a row that names nothing shares nothing unless an `unsafe` block answers for it. There is no initialiser, `const` evaluation or `LazyLock`: a type whose zeros mislead (`Option`, whose zeros are `Some`) is refused, and an enum whose first variant is empty says "not made yet".

**A handle C must release is linear, not a `Drop`.** rusqlite finalizes a `Statement` and closes a `Connection` in `Drop`, and a `Transaction` dropped without `commit` rolls back, so a forgotten `commit` is a silent rollback and a failed `sqlite3_close` is swallowed. In `examples/ffi/sqlite/` the effect's `Conn` and `Stmt` and the program's `Tx` are `linear`: leaving out a `finalize`, the `close` or a `commit` is ``error[R-Linear]: linear value `s: sqlite3::Stmt` is not consumed before its scope ends``, each answering its result code where the program can read it. The rollback an error needs is still automatic: `#[on_abort = rollback]` on `Tx` runs `rollback` when an insert aborts, and only then; a path that ends normally must still `commit` or roll back.
