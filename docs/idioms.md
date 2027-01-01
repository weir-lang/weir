# Idiomatic Weir

Which of the legal forms to write. docs/reference.md says what the language accepts; this page says what Weir code in this repository looks like, so that examples, std, tests and the tutorial teach one style. Read it before writing `.weir`, and hold code you review to it.

It grows with the language. When a review rewrites code that checked into a better form, the form goes here; when the language gains a construct that replaces an idiom, the idiom changes here and the code that used the old one migrates in the same change (0.x keeps no compatibility, CHANGELOG.md). Each ` ```weir ` block is a program that `cargo test --test examples` runs, its `//> ` lines what `weir run` prints (`weir test` for a program with no `main`), and that `cargo test --test fmt` holds to `weir fmt`'s layout. A rewrite meant to keep behaviour is checked with `weir elaborate` before and after: it prints every literal with its type and every `let … else` as the `match` it is, so a diff shows what moved. A rewrite of examples/ or tests/std/ also runs `cargo test --test cli` and `--test native`, which pin positions, explained paths and halt messages of those files and of text they patch, and `--test examples`, which runs every example's `#[test]`s. Where the language makes an idiom impossible, docs/roadmap.md "Known issues" names the gap.

| Instead of | Write | § |
|---|---|---|
| `match o { Some(x) => { … }, None => () }` | `if let Some(x) = o { … }` | 1 |
| `let x = match o { Some(x) => x, None => return … };`, `let Some(x) = o else { return … };` on an `Option` | `let x = o ?? return …;` (`?? continue`, `?? break`); `let … else` for any other pattern, or an `else` that does work first | 1 |
| `match r { Ok(v) => v, Err(e) => return Err(e) }` | `r?` | 1 |
| Rust's `try_fold(0, \|r, d\| r.checked_mul(10)?.checked_add(d))` for a fold that can fail | `for d in v.iter() { r = r.checked_mul(10)?.checked_add(*d)? }`: as short, and std's `try_fold` steps `*acc` in place (`\|acc, d\| { *acc = …?; Ok(()) }`) | 24 |
| `match r { Ok(v) => Some(v), Err(_) => None }` | `r.ok()`; likewise `r.err()`, `o.ok_or(e)`, `o.map(f)` | 1 |
| `if let Some(x) = o { Some(f(x)) } else { None }`, a `match` likewise, because `f` writes a table or may abort | `o.map(\|x\| f(x))`: the closure writes a captured `&mut` (`o.map(\|n\| names.add(n))`) and performs what the row around it has. Keep the `if let` where the body returns, breaks or uses `?`, which leave the function and not the closure | 1 |
| `let x = self.spare; self.spare = None;`, `replace(&mut self.spare, None)` | `self.spare.take()` | 1 |
| `if !seen.contains(&x) { seen.push(x) }`, a scan of a `Buf` for each element | `seen.insert(x)` on a `HashSet`, `true` where `x` is new; it iterates in the order of insertion until a `remove` | 1 |
| `for _ in 0..n { v.push(0) }` | `v.resize(n, 0)`; `v.resize_with(n, \|\| Buf::new())` for values each made anew | 1 |
| a second `Buf` filled with the elements to keep, a `while` that calls `remove(i)` | `v.retain(\|x\| …)`, one pass in place; `HashMap`, `HashSet` and `Deque` have it too | 1 |
| a loop that overwrites `last` at each match, or counts down | `v.iter().rfind(\|x\| …)`; its index is `v.iter().rposition(\|x\| …)` | 1 |
| `match o { Some(v) => v, None => d }`, `o.unwrap_or(d)`, `o.unwrap_or_else(\|\| d)` on an `Option` | `o ?? d`: `d` is evaluated only on `None`, with no closure | 1 |
| `match m.get(&k) { Some(v) => *v, None => 0 }` | `m.get(&k).copied() ?? 0`; `cloned()` for a `Clone` value | 1 |
| `m.get(&String::from_str(w))`, or `get_mut(&w)` then `insert(w, 1)` with `w` made from bytes: an owned key built to look one up | `m.get_view(w.as_bytes())`, `m.get_or_insert_view(b, \|b\| (key, 0))`: a `String` or `Buf<u8>` key looked up by its bytes, a struct key by a view of its own (`std::cmp::KeyView`), the key made only on a miss | 1 |
| `m.get_or_insert(k, \|\| Buf::new())`, a closure where the value goes | `m.get_or_insert(k, 0)` for a value at hand, `m.get_or_insert_with(k, \|\| Buf::new())` for one made only on a miss | 1 |
| `if !v.contains(&x) { v.push(x) }`, a list that takes each value once | `s.insert(x);` with `s: HashSet<T>` (`std::set`): it iterates in the order its values came, and answers whether `x` was new; the `Buf` where the list is known to be a few values | 1 |
| `rows[usize::from(id.0)]`, `u32::try_from(rows.len()).expect("…")`, a `Buf<Option<T>>` grown by a loop before each write, masks and shifts over a `Buf<u64>` | `std::id`: `impl Id for RowId = DeriveId;`, then `rows.at(id)` and `rows.push(x)` of a `Table<RowId, Row>`, which another table's id does not index; a `Slab` for rows that go, in place of a list of free ids beside the table; an `IdMap` for a value of some ids, a `BitSet` for a set of them or of small integers, an `Interner` for the distinct values and their numbers | 5 |
| Tarjan's algorithm by hand, `next` links through a `Buf` of edges, a depth-first walk that recurses | `std::graph`: `Edges::from_pairs(n, &pairs)`, then `components()`, `order()` (a topological order, or the cycle) or `reached(&from)`; `of(n)` is the edges of a node as a slice | 1 |
| A body of `panic("todo")` so that callers check first, its row then unused | `fn plan(xs: &Buf<Int>) -> Buf<Int> with Alloc, Panic { ?plan }`: the hole takes any type and row, and `weir check` lists it (`W-Hole`) beside the callers' own errors | 7 |
| `for i in r.start..r.end` over a `Range` a function answers or a field holds | `for i in r`, `for i in rows(b)` | 4 |
| `match key { x if x == b"get" => …, x if x == LIMIT => … }`, a guard that compares with a literal or a `const` | `match key { b"get" => …, LIMIT => … }`: the pattern is counted in coverage and an arm it repeats is warned of, which a guard hides | 1 |
| `match o { Some(s) => s, None => String::new() }` | `o ?? String::new()`: an owning or costly default is made only on `None` | 1 |
| `match op { Add \| Sub => true, _ => false }`, a function of five lines for one such test, `if let P = e { true } else { false }` | `op is Add \| Sub`, any pattern that binds nothing: `(w, on) is (Inline, _)`, `&b[..] is [b'0', b'x' \| b'b', ..]`; `!(o is None)`. A test used at several places, or a `pub` one, keeps its name, its body the one line | 1 |
| `match r { Ok(_) => { … }, Err(_) => () }`, a payload never read | `if r.is_ok() { … }`; `if send(fd, &b) == Ok(1) { … }` for the one success that counts | 1 |
| `loop { match c.next() { Some(x) => { … }, None => break } }` | `while let Some(x) = c.next() { … }` | 1 |
| `\|p\| p.0 +% p.1`, `\|x\| *x`, a closure whose first line takes its parameter apart | `\|(a, b)\| a +% b`, `\|&x\| x`: a closure's parameter takes the pattern a `let` does | 1 |
| `Some(x) => *x`, `let y = *r;` after binding a borrow of a `copy` value | `Some(&x) => x`, `while let (Some(&x), Some(&y)) = (a.get(i), b.get(j))`, `for &x in &xs`: the `&` pattern copies through the borrow | 1 |
| `match op() { Ok(_) => (), Err(f) => abort(…f…) }` | `if let Err(f) = op() { abort(…f…) }` | 1 |
| `match o { Some(v) => v, None => Panic.panic("m") }` | `o.expect("m")` (`Option` has it too) | 1 |
| `for i in 0usize..n`, `c.lines +% 1usize` | `for i in 0..n`, `c.lines +% 1` | 2 |
| `+%` to quiet R-OverflowFact on a sum that can overflow | `+` with `Panic` in the row, or `checked_add` | 3 |
| a total by `wrapping_sum()`, a checksum by `sum()` | a total is `sum()` (or `product()`), with `Panic` in the row: it traps as `+` does; a checksum or hash is `wrapping_sum()`, the `+%` form | 3 |
| `Panic` in a row only for `b[i]` | `for i in 0..b.len()`, or a dominating `if n <= b.len()` | 4 |
| `lo <= i && i < hi`, `c < b'0' \|\| b'9' < c` | `lo <= i < hi` or `i in lo..hi`, `!(c in b'0'..=b'9')`: each operand written and evaluated once, the same facts | 4 |
| `for i in 0..a.len() { … a[i] … b[i] … }` over two slices of one length, a `zip` whose leftover would be a bug; an index loop, or `iter().enumerate()`, that wants each element of a slice and its index | `for x in a, y in b { … }`, which checks the lengths; `for x in a, i in 0.. { … }`, `a` an iterator too | 4 |
| `if f(x) { any = true }`, `let s = f(x); any = any \|\| s`, to run `f` whatever `any` is | `any \|= f(x)` | 1 |
| `let s = self.f; let t = item(); g(s, &t)`: a `let` only to lend a value or to keep the order | `g(self.f, &item())`: a value may be lent wherever it stands, and what is written first runs first | 14 |
| `match a { Some(x) => Some(x), None => b }` | `a.or(b)`; `a ?? d` where `d` is a payload | 1 |
| `let tag = &p[..4]; let body = &p[4..];` after a length test | `let [tag @ ..[4], body @ ..] = p else { return None };` | 4 |
| `if 0 < n { s[n -% 1] }`: a wrapping index, which no fact follows | `if 0 < n { s[n - 1] }`: the facts follow `-`, and here keep it from overflowing | 4 |
| `if i +% j < a.len() { a[i +% j] }`, `if f(x) < n { v[f(x)] }`: a test of an expression or call as written, which gives no fact | `let k = i +% j; if k < a.len() { a[k] }`: bind it, then test and index the local | 4 |
| `if k <= 21 { … &d[k..] … }` at every call of a helper that knows `k <= 21` | `ensures result <= 21` on the helper; no test at its calls | 4 |
| one struct literal of zeros at every site, three field-by-field `+%` | `const ZERO` and an `add` method on the type | 5 |
| `struct Meters: copy { v: f64 }` read `m.v`, to give one value a type of its own; a `fn new(x)` only to build one | the newtype `struct Meters(pub f64): copy;`, built `Meters(x)`, read `m.0`, matched `Meters(x)`: no name to invent, and it costs what the `f64` does | 5 |
| `Options { retries: 3, verbose: false, port: 80 }` at every site, or a `fn new(port: u16) -> Options` only to fill the same settings | field defaults, `retries: usize = 3`, and literals that write what differs, `Options { port: 80 }`; a constructor where the starting value allocates or needs a capability | 5 |
| `const fn` on a function only its own package's `const`s call; a library's `pub fn` its users' `const`s need, left unmarked | no mark within a package; `pub const fn` on what another package's `const` may call, a promise its next release keeps | 5 |
| `match r { Ok(v) => v, Err(_) => Panic.panic("m") }` in a test | `r.expect("m")` for a setup step, whose halt shows the error by `Debug` (`m: NotFound`); `assert_ok(r)` for a check | 6 |
| `if a != b { Panic.panic("…") }`, `if f(1) != 80 \|\| f(7) != 80 { … }` in a test | `assert_eq(a, b)`, one per compared value | 6 |
| a `check(got, want)` helper in a test file, `let Err(m) = r else { Panic.panic("…") };` | `assert_eq`, `assert_err(r)`, `assert_some(o)`, `assert_contains(text, part)`, `assert_near(x, y, tol)`; `impl Debug for T = DeriveDebug;` for a type of your own | 6 |
| `let a = [0u8; 5]; a.put_str(0, "a.txt");` | `b"a.txt"` | 8 |
| `let b = [0u8; 4]; b[0] = b'p'; b[1] = b'i'; …` | `let b: [u8; 4] = [b'p', b'i', b'n', b'g'];` | 8 |
| `loop { if c { … } else { break } }`, `if c {} else { x }` | `while c { … }`, `if !c { x }` | 1 |
| `48u8`, `c -% 55u8` | `b'0'`, `c -% b'A' +% 10` | 8 |
| `fn put_u64(out, v) { let b = [0u8; 8]; store_le(&mut b, 0, v); … }`, `get_u64(b, &mut at)` testing the length | `std::wire`'s `put_u64_le(&mut out, v)` and `let c = Cursor::new(b); c.get_u64_le()?` | 8 |
| a `while sent < b.len() { match s.send(&b[sent..], None) { … } }` loop, its `recv` twin | `s.send_all(b, None)?`, `s.recv_exact(&mut b, None)?` (`std::net`'s `Socket`) | 8 |
| a `while done < b.len() { … read_at(&mut b[done..], off +% done)? … }` loop; a loop that reads chunks and appends or sends them | `f.read_exact_at(&mut b, off)?`; `std::io`'s `read_exact`, `read_record`, `read_rest(&mut out, max, from)` and `copy(max, from, to, &mut scratch)`, the source a closure, `\|b\| f.read_next(b, &mut at)` | 8 |
| a bare `Fd` from the device ops, `spawn(move(c on_abort { close(c) }) …)` | `Listener::bind(addr, n)?`, `l.accept(None)?`, `Socket::connect(addr, None)?`, `spawn(move(s) \|\| serve(s))`: the handle closes itself, a task cancelled before it starts included (`std::net`) | 8 |
| a `while i < b.len() { if b[i] == b'\n' { … } }` loop to find, count or skip bytes | `find(b, i, b'\n')`, `count`, `skip_while`, or `for blk in blocks(b, i, fill)` with `blk.eq(c)` masks (`std::scan`) | 9 |
| a hand-written `contains`, `rfind`, `starts_at`, `repeat` or decimal append over bytes or text | `b.rfind(p)`, `b.find_any(set)`, `b.strip_prefix(p)`, `b.repeat(n)` on bytes, `std::bytes::contains(b, p)` for a subsequence, `put_uint(&mut out, n)`; `s.find(p)`, `s.split(",")`, `s.trim()` on a `Str` or `String`, `out.push_fmt(&n)` into a `String in heap` | 9 |
| `trim(b)`, `find(b, p)`, `parse_u64(w)`: `std::bytes`' functions called as functions | `b.trim()`, `b.find(p)`, `w.parse_u64()`, on a `&[u8]`, a `[u8; N]` or a `Buf<u8>` | 8 |
| `v.as_bytes()` or `&v[..]` to pass a `Buf`'s elements for a `&[T]` (a `Buf<u8>`'s for a `&[u8]`) | `&v` (`&mut v` for a `&mut [T]`), `b` itself for a `b: &Buf<T>`; `&v[a..b]` for a range | 8 |
| a hand-written `Simd` loop where `std::scan` has the kernel; `v >> Simd::splat(4)` with `Panic` in the row; a table as a `load` from a view | `std::scan`; `v >> 4`; `const T: [u8; 16] = […]` and `Simd::from_array(T)` | 9 |
| a handler installed inside library code | the effect in the function's row; the handler in `main` or the test | 7 |
| `with A { with B { with C { … } } }` where all three last to the end of the block | `with A; with B; with C;`, a line each, then the work; braces where a handler must finish earlier, or around one short call | 7 |
| an `enum` of policies matched at every use in a hot loop, or a policy handed down as a parameter, where one choice holds for the whole run | an effect with one handler per policy, installed where the choice is made: `if dense { with Table(t) { search() } } else { with Sparse(m) { search() } }`; each handler gets its own instance, with no branch per operation | 29 |
| `replace(&mut self.head, node);`, `let _old = replace(p, v);`: a `replace` whose result is dropped | `self.head = node;`, `*p = v;`: an assignment drops the old value; `replace` where it is wanted | 10 |
| a handler borrowing a `&mut Buf` or `&mut HashMap` its installer made only to lend it, or a `finally` that only destroys its fields | the handler owns it, `handler Sparse(mut best: HashMap<K, V>) for Seen with Alloc`: its state is dropped where the `with` ends; a borrow where the installer reads it after | 10 |
| `c.cur = b` with `cur: Box<T>` behind an `Rc`, an `&` or a `shared` receiver | `cur: Mutex<Box<T>>` changed in `with_lock`, the value kept inline, or an exclusive receiver | 10 |
| an op answering `&*self.h` or `&mut *self.h` with `h: &mut T`, `&self.n` of a `mut` field, `&self.v` with `v: T` a handler's type parameter | `h: &T` and `self.h` where the handler only reads; `peek(f: fn(&T) -> R)` answering `f(self.h)`, `poke(f: fn(&mut T) -> R)`, where it writes; `self.n` by copy where the value is small | 11 |
| `let j = g(b); f(b, j)` with `b: &mut T`, `j` used once; `let id = cx.fresh(); cx.keep(id)` | `f(b, g(b))`, `cx.keep(cx.fresh())`: the inner call ends before the outer one takes `b` | 12 |
| `if let Some(x) = o { if c { … } }`; `if let P(x) = e { c } else { false }` | `if let Some(x) = o && c { … }`; `let P(x) = e else { return false }; c`, or the chain where an `if` tests it | 1 |
| `v[usize::from(i)]` with `i` a `u8`, `u16` or `u32` | `v[i]` | 4 |
| `&self.n`, `&mut self.n` of a `mut` field in a `shared` handler's clause | `self.n` read by copy; `let s = self.s; s.hi = …; self.s = s`; lend only fields not declared `mut`, or lend the field inward to a callback (§11) | 13 |
| `println(&"text")`, `println(f"text")` with no hole, `m.get(&"key")`, `v.contains(&3)` | `println("text")`, `m.get("key")`, `v.contains(3)`: a literal, and a `Str` value, is lent where the callee declares a `&T` | 14 |
| `eval(&**a)` with `a: &Box<Expr>`, `size(&*m)` with `m: &mut T`, at a call | `eval(a)`, `size(m)`: a call weakens the reference to the one it declares | 14 |
| `Neg(b) => match &**b { Neg(inner) => …, _ => … }`, `match &**t { … }` with `t: &Box<Ty>` | `Neg(Neg(inner)) => …`, `match t { … }`: through a borrow a pattern reaches what a box holds | 14 |
| `destroy old` (or an implicit drop, or a discarded `Some(v)`) of a value that frees, inside code within `realtime` | `dead.retire_or_abort(old)` into a `std::retire::Reclaimer` made before the limited code; `dead.reclaim()` after it | 15 |
| `with Clock` on a function within `realtime` or `nopause` that calls `sleep` | `with Clock {sleep: tail}`: only a clock whose `sleep` never pauses is accepted; a function that only calls `Instant::now()` keeps `with Clock` | 15 |
| `r.unwrap()` or `r.expect("m")` on a `Result` inside code within `realtime` or in a `terminal` clause | `r.ok().unwrap()`, `r.ok().expect("m")` or a `match`: `Result`'s own run the error's `Debug` to show it, which may diverge (`R-Residual`, `R-Conform`) | 15 |
| `f: Box<dyn Fn(&[T]) -> T>` built with `Box::new(\|xs\| …)` | `f: Box<dyn Fn(&[T]) -> T>` built with `f: \|xs: &[T]\| …` | 16 |
| `(*b).clone()` then dropping `b`, or `replace(&mut *b, placeholder)`, to take a value out of an owned box | `Box::into_inner(b)` | 18 |
| `impl<T> Stack<T> { fn len … }` beside `impl<T: drops {Alloc}> Stack<T> { fn push … }`, split only for the bound | one `impl<T: drops {Alloc}> Stack<T>` holding both: `len`, with no `Alloc` in its row, takes no bound | 19 |
| `file.write_all(String::from_fmt(f"…").as_bytes())?` on a `Writer` per line, number or record | `let out = dir.create(p)?.buffered();`, `out.write_fmt(f"…")?` per piece, `out.close()` | 20 |
| `s.push_string(&String::from_fmt(f"…"))`, `let t = String::from_fmt(f"…");` only to write `t`: a `String` built to be copied | `s.push_fmt(f"…")`, `println(f"…")`, `out.write_fmt(f"…")`: `f"…"` formats into the sink, no `String` | 20 |
| a run of `out.extend_from_str(…)` and `put_uint(out, n)` that writes one line into a `Buf<u8>`; `if 0 < i { out.extend_from_str(", ") }` in a loop | `append_fmt(out, f"  let {name} = v{n};\n")`, no slower; `joined(&xs, ", ")` in the hole, or `put_joined(it, ", ", \|x\| …)` under `with ToBuf(out)` | 20 |
| `Spec { width: 4 }.int(&n)`, a hand-written hex digit loop, `f"{debugged(&v)}"`, for a literal width, radix or precision | a hole's format specification, as Rust's: `f"{n:04}"`, `{b:02x}`, `{x:.3}`, `{v:?}`, `{name:<12}`; a `Spec` for a width or precision known only at run time | 20 |
| `fn int_arg(i, d) { let Some(a) = arg(i) else { return d }; parse_int(a.as_bytes()).unwrap_or(d) }`, an index loop over `arg(i)` testing for `-` | `std::args`'s `parse_arg_or(i, parse_int, d)`, where a wrong argument may mean the default too; for flags a struct read by `std::cli::from_env` | 21 |
| a `while let Some(arg) = p.next()?` loop with an arm an option, and a usage text beside it | `struct Options { jobs: usize, verbose: Bool, … }`, `impl Args for Options = DeriveArgs;` and one `opt(…)` line a field; the loop only where options override each other by their order | 21 |
| a `Log` effect of the program's own, a `verbose: Bool` threaded through calls | `std::log`: `info(f"…")` with `Log` in the row, the handler (`ToStderr`, `Capture`, `Discard`, `Filter`, or one of yours) chosen in `main` | 21 |
| counters threaded through calls, numbers packed into a result, or a copy of the program, to see what a run did | `debug(f"…")` with `Log` in the row; `main` installs `ToStderr`, a test or a benchmark `Discard` | 21 |
| a binder, import, `mut` field or private item nothing uses, kept "for later" | delete it; a binder an interface fixes (a trait impl's or a clause's parameter, a `let` whose value must live to the scope's end) is named `_x`, which `S-UnusedVar` never reports (surface.md §12) | 1 |
| a test's input cut down until `weir test`'s fuel holds it | the full-size test, run compiled by `weir test --native`; small cases under `weir test`, where the monitors watch them | 6 |
| a `fn describe(e) -> String`, or a `match` on the error at each place that prints it | `impl Display for E` with `f"…".fmt()` in each arm of `fn fmt(&self) with Fmt`; then `f"{e}"` | 22 |
| `parse: fn(&[u8]) -> T with Alloc, Panic {panic: terminal}`, the row repeated in every caller's signature | `P: Fn(&[u8]) -> T`, called `parse(b)`, with `P::E` in the row: each caller supplies what its own callback performs | 23 |
| a callback parameter with `Throw<E>` in its row | a callback answering `Result<T, E>`, read with `match` or `?`; the function's own helpers throw (§29) | 24 |
| a private helper answering `Option<Unit>` or `Result<Unit, E>` whose every caller writes `?` | `Throw<E>` in its row and `throw(e)` where it fails; its calls are statements, and the one caller that wants a value writes `catch(\|\| …)` | 29 |
| a loop pushing each `Ok` item into a `Buf` and returning the first `Err` | `it.try_collect()?` over an iterator of `Result`s: a `Result<Buf<T>, E>`, which pulls no further than the first `Err` | 24 |
| `perf report` on a build without `-g`, which names only functions | `weir build -O -g`, then `perf record` and `perf annotate`, which shows each instruction under its Weir line | 25 |
| `xs[to] = match … { … => Whole(n) }` of an enum, in a loop that is hot | the arms store, `=> xs[to] = Whole(n)`, over a `match` of the places | 25 |
| `const EXAMPLES: Unit = examples();` that nothing reads, to check a puzzle's examples as the program compiles | `const _: Unit = examples();`, which is never reported unused | 26 |
| `once fn size_errno(f) cont k { let r = size_errno(f) on_abort { cancel k }; resume k(r) }`, one a clause for every operation a handler only passes on | `fn size_errno(f) { size_errno(f) }`: a clause's value answers its operation; `..Fs`, the handler's last item, for all of them | 7 |
| `[v] { [f]: f::blank() }` over a trait nothing implements, `[f]: loop { }` or `[f]: Panic.panic(…)`, to build a variant with no fields from its binder | `[v] {}`, over a concrete enum none of whose variants has a payload field | 26 |
| `match b { b"red" => Some(Red), b"green" => Some(Green), … }`, an arm a variant, to read one by its name | `comptime for v in variants::<Colour>() { if v.name.as_bytes() == b { return Some([v] {}) } }`: a variant added later is read too | 26 |
| `match d { Up => 0, Right => 1, Down => 2, Left => 3 }`, an arm a variant, for Rust's `d as usize` | `impl Ordinal for Dir = DeriveOrdinal;` (`std::cmp`) and `d.ordinal()` | 26 |
| a `Pool` installed per fork-join, or a `Join` per task only to wait for it | `with Scope(open()) { fork(\|\| …); … }` under the executor in scope, its tasks borrowing what is bound outside the `with`; a helper that forks into its caller's scope has `Fork inside(x)` in its row | 27 |
| a doc comment's code fragment, or an example under every `pub fn` | a whole program (`use`, `fn main() -> T with …`, `//> ` lines) where a run says more than the doc's sentence, run by `weir test` | 28 |
| `#[inline]` or `#[inline(always)]` written by habit on small functions, `always` on every helper of a kernel | no hint where LLVM already inlines; `#[inline]` on a hot helper a profile shows as a call of its own, kept when `perf stat` says it pays; `always` only where `#[inline]` is not enough | 30 |
| `struct RectOf { w: Int, h: Int }` whose one use is the payload of `Rect(RectOf)`; `Rect(Int, Int)` whose arms must know which is the width | `enum Shape { Rect { w: Int, h: Int }, … }`, built `Shape::Rect { w, h }` and matched `Rect { w, .. }` | 31 |
| `Opts { a: o.a, b: o.b, depth: 3 }`, or `let S { b, c, .. } = s; S { a: x, b, c }`, to change one field | `Opts { depth: 3, ..o }`, `S { a: x, ..s }`; `o.depth = 3` where `o` itself is to change | 31 |
| `with Tally(&mut n) { … }` around some of the code that uses a value, to count what the value holds; `Buf::with_capacity[a](n)`; a search for `reset` on an arena | the work in an arena of its own, made under the handler: `with Tally(&mut n); let own = arena(); with own { … }`; a new arena for the next round | 33 |
| `replace(&mut self.lines, Buf::new())`, a field read behind a `&mut` and left empty | `take(&mut self.lines)` (`std::default`), for any type with a `Default`; `replace` for a value of your choosing | 34 |
| `Buf::with_capacity(v.len())` and a loop that pushes one item for each | `v.iter().map(f).collect_exact()`: the storage is taken once; `collect()` where the length is not known. Keep the loop where the body leaves the function, or lends what it goes over to a call that writes it | 34 |
| `while let Some(n) = next { …; next = nodes[n].next }` | `for n in successors(first, \|n\| nodes[n].next) { … }`, `.any(…)`, `.find(…)`; keep the `while` where the body writes the nodes | 34 |
| `partition_point`, then a `while` over what has the same key; `while end < v.len() && v[end].k == v[at].k { end += 1 }` | `for x in v.equal_range_by(\|x\| x.k.cmp(&k))` over a sorted slice; `for run in v.chunk_by(\|a, b\| a.k == b.k)` | 34 |
| `Buf::from_slice(s.as_bytes())` of a `String` built for its bytes | `s.into_bytes()`: no copy | 34 |
| `if m.contains_key(&k) { … } else { m.insert(k, v); … }` | `if m.try_insert(k, v).is_err() { … }`: one lookup, and the `Err` gives both back | 34 |
| `v.reverse(); while let Some(x) = v.pop() { … }` to take each element in order; `reverse`, `truncate`, `reverse` to drop the first ones | `for x in v.into_iter() { … }`; `v.remove_range(0, n)` | 34 |
| a second `Buf` for a body whose length is written before it | `put_prefixed(&mut out, Prefix::Varint, \|out\| …)` (`std::wire`) | 34 |
| `if n < 64 { 1 << n } else { 0 }`, `(at + align - 1) & !(align - 1)` | `1u64.unbounded_shl(n)`, `at.align_up(align)`, which panics where `align` is no power of two | 34 |
| `t[(x & 7).wrap::<usize>()]`, `let (i, j) = (x & 7, y & 7);`, `min(n, b.len())` before an index | `t[x.wrap::<usize>() & 7]`, a `let` each, `if n < b.len() { n } else { b.len() }`: the bound goes with the last step and the one name | 4 |
| `F: Fn(&[u8]) -> T` for a callback that reads a file, sleeps or receives | `f: fn(&[u8]) -> T`; under `F: Fn` nothing may wait | 23 |
| an `Fs` of the row used in a parallel loop's item or in a task; `std::net::Evented` in a program with files and no sockets | `with Blocking;` (`std::fs`) the first line of the item or the task | 35 |
| a child after another; a thread by hand for each child | a `fork` a child under a `Pool` of as many threads as children are to run at once | 36 |
| `Alloc portable, Fs local portable` on each `pub fn` of a module over files | `pub row Files = Alloc portable, Fs local portable;`, then `with Files` | 37 |
| `each(&self.a, \|x\| self.b.add(x))`, `let l = &mut self.rows[i]; l.a.extend_from_slice(&l.b)` | a `for` over `self.a`; a function given `&self.a` and `&mut self.b`; a method of the row | 38 |
| `fn next(text: &[u8], at: &mut usize) -> &[u8]`, whose answer holds `at` borrowed too | `-> &{text} [u8]` | 38 |
| `Rc` and `Weak` for parents and children, `Option<Box<Node>>` for a graph | a `Table<NodeId, Node>` that owns the nodes, links by `NodeId` | 39 |

## 1. One case: `let … else`, `if let`, `?`, `??`, a method

A `match` whose other arm is `()`, a `continue`, a `break`, a `return`, an `abort` or a panic takes one case, and the forms for one case keep the code flat: `if let` when the other case does nothing, `let … else` when it leaves (the names stay bound for the rest of the block), `while let` for a loop that runs while the case holds, either with the tests that go on from the names (`if let Some(n) = o && n > 3 { … }`) in place of an `if` inside, `?` when it passes the error or `None` up (through conversions: `usize::try_from(get8(b, i)?)?`; a `Result` into an `Option` function: `from_bytes(b).ok()?`), `??` when an `Option` has a default or a way out (`o ?? d`, `let x = o ?? continue;`), and `ok`, `err`, `ok_or`, `map`, `copied`, `is_ok`, `is_some` or `expect` when it converts or tests. A lookup with a default is one line, `m.get(&k).copied() ?? 0` (`cloned()` where the value is `Clone` and not `copy`). `??` is the `match`, so its right side runs only on `None`, as written there: a default with effects, a cost or memory of its own (`o ?? String::new()`) is made only on the empty case, with no closure, and a `return` or `?` in it leaves the function. On a `Result`, `unwrap_or_else(|e| …)` keeps the error for the default; `unwrap_or(d)` evaluates `d` on every path and drops the unused value with no capability, so an owning `d` there is R-TypeBound. A `let … else` keeps the patterns `??` has not (a `Result`'s `Ok`, a nested or slice pattern) and an `else` that does work; that `else` may do work before it leaves: log, close a resource taken earlier, then `return`, `break acc`, `continue`, `abort(…)` or a `raise` op. Inside a closure, `return` leaves the closure, so a closure body takes `let … else { return -1 };` too. A small `fn … -> Option<T>` built with `?` and a `?? d` at its caller replaces a nest of matches with one default (examples/echo.weir `port_arg`). The same flattening applies to plain control flow: a `loop` whose body is `if c { … } else { break }` is `while c { … }` (a `loop` stays where it `break`s with a value), and an `if` with an empty then-branch is `if !c { x }`.

Keep `match` when two or more arms do work (as `count` in `main` of examples/wc.weir does), when the other arm needs the error's payload (`Err(f) => abort(jfail(c, f))`: a `let … else` binds nothing in its `else`), and when an arm has a guard (`Ok(k) if k > 0 => …`). A shape the input must have is one `let … else` too: `let [b'[', inner @ .., b']'] = word else { return None };` in place of a `strip_prefix` and a `strip_suffix`, each with its `return`. In a loop a benchmark times, `if let`, `let … else` and `??` compile to the `match` they abbreviate, but a method (`is_none`, `map(…).unwrap_or(…)`) may not: measure it with `perf stat -e instructions:u` before keeping it. Nesting deeper than three levels is the sign to look for: examples/wc.weir was eight deep before it was written this way.

```weir
use std::buf::{Buf};

fn digit(c: u8) -> Option<Int> {
    if c in b'0'..=b'9' { Some(Int::from(c -% b'0')) } else { None }
}

fn pair(a: u8, b: u8) -> Option<Int> {
    Some(digit(a)? *% 10 +% digit(b)?)
}

fn checked(x: Int) -> Result<Int, Str> {
    if x < 50 { Ok(x) } else { Err("too big") }
}

fn main() -> Int with Alloc {
    let s = b"4x2";
    let sum = 0;
    for i in 0..s.len() {
        sum +%= digit(s[i]) ?? continue;
    }
    if let Some(n) = pair(b'1', b'9') {
        event("a pair");
        sum +%= n;
    }
    let Err(m) = checked(99) else {
        event("99 passed");
        return -1
    };
    event(m);
    let stack: Buf<Int> = Buf::new();
    stack.push(3);
    stack.push(4);
    while let Some(top) = stack.pop() { sum = sum +% top }
    if let Ok(n) = checked(sum) && n == 32 { event("32") }
    checked(sum).map(|x| x *% 2).unwrap_or(0)
}

//> outcome: value 64
//> trace: a pair, too big, 32
```

Std's methods take a closure that writes what it captures and performs what its caller's row has, so a loop or an `if let` is not needed for that:

```weir
use std::buf::{Buf};
use std::set::{HashSet};

struct Names {
    seen: HashSet<Str>,
    spare: Option<Int>,
}

impl Names {
    // How many names there are once `n` is among them.
    fn add(&mut self, n: Str) -> usize with Alloc {
        self.seen.insert(n);
        self.seen.len()
    }
}

fn added(names: &mut Names, n: Option<Str>) -> Option<usize> with Alloc {
    n.map(|n| names.add(n))
}

fn main() -> Int with Alloc {
    let names = Names { seen: HashSet::new(), spare: Some(7) };
    for n in ["b", "a", "b"] {
        added(&mut names, Some(n));
    }
    for n in &names.seen { event(*n) }
    let v: Buf<Int> = Buf::new();
    v.resize(4, 1);
    v.extend_from_slice(&[5, 8, 9]);
    v.retain(|x| *x != 8);
    let last = v.iter().rfind(|x| **x < 9).copied() ?? 0;
    let spare = names.spare.take() ?? 0;
    v.len().wrap::<Int>() *% 100 +% last *% 10 +% spare +% (names.spare.take() ?? 0)
}

//> outcome: value 657
//> trace: b, a
```

## 2. A literal's suffix only where nothing fixes its type

An unsuffixed literal takes the type its context expects: the other operand's, on either side, the parameter's, the annotation's (reference.md §1.4). Write the suffix, or annotate the `let`, only where nothing does, as for a new local; `0usize..n` with `n: usize`, `+% 1usize` on a `usize` and `let h: u64 = (14695981039346656037 ^ seed) *% …` with `seed: u64` are noise. Two places keep one: a fresh array, `[0u8; N]` (`[0; N]` is an array of `Int`); and a literal that fixes a handler's answer type (`255u8` in a `panic` clause), which is read before the `with` that uses it.

```weir
fn digits(n: usize) -> usize {
    let d: usize = 1;
    let m = n;
    while 10 <= m {
        m /= 10;
        d +%= 1;
    }
    d
}

fn main() -> usize {
    let big = digits(12345);
    for _ in 0..big {
        event("digit");
    }
    big +% digits(0)
}

//> outcome: value 6
//> trace: digit, digit, digit, digit, digit
```

## 3. The operator says what overflow means

`+`, `-`, `*` and their compound assignments `+=`, `-=`, `*=` trap, so they put `Panic` in the row or need a fact that proves them (reference.md §3.1). Pick the operator by what an overflow would be: a bug, so `+` and `Panic` in the row; the intended arithmetic, as in a hash, so `+%` and `*%`; the caller's to handle, so `checked_add`. An iterator's total is chosen the same way: `sum()` and `product()` trap as `+` and `*` do, so `xs.iter().copied().sum()` puts `Panic` in the row (`total` below), and `wrapping_sum()` and `wrapping_product()` are the `+%` and `*%` forms, for a checksum. R-OverflowFact proves an operator, not a call: `sum()` keeps its `Panic` even over items a fact bounds, so where the total cannot overflow and `Panic` must stay out, write `wrapping_sum()`, or the loop whose `+` a dominating `if` proves. A dominating `if` that the code needs anyway proves the operation and keeps `Panic` out (`next` below). Never write `+%` only to quiet R-OverflowFact on a value that can really overflow: that turns a trap into a wrong answer. Where the left side repeats, write the compound form of the operator chosen, `h *%= p`, `n +|= 1`, `bits |= m`, `x <<= 1`, not `h = h *% p` (reference.md §3.2): it says the place once.

```weir
fn fnv(b: &[u8]) -> u64 {
    let h: u64 = 14695981039346656037;
    for i in 0..b.len() {
        h ^= u64::from(b[i]);
        h *%= 1099511628211;
    }
    h
}

fn next(i: usize, n: usize) -> usize {
    if i < n { i + 1 } else { n }
}

fn total(xs: &[u32]) -> u64 with Panic {
    xs.iter().map(|x| u64::from(*x)).sum()
}

fn main() -> u64 with Panic {
    let a: [u32; 3] = [1, 2, 3];
    total(&a[..]) + u64::from(next(4, 9).wrap::<u32>()) + fnv(b"") % 10
}

//> outcome: value 18
//> trace:
```

## 4. Index and slice under the facts the code has

Borrow a subrange directly in a loop header when you need part of a collection: `for i in 0.., &byte in &packet[2..]` counts from zero at the first payload byte. When all elements are wanted, pass the original view rather than slicing it again: the checker can use facts about that view's length directly.

For a bounded index use `lo <= i < hi` or `i in lo..hi`. For two slices that must have the same length use `for x in a, y in b`, not a `zip` that ignores the longer slice's tail. When a field of a packet is several elements wide, bind a view in the pattern: `let [tag @ ..[4], body @ ..] = packet else { return None };`.

`b[i]` and `&b[..n]` need `Panic` or a fact that puts the index in range (reference.md §3.7). Loop over `0..b.len()`, so the loop bound is the fact; pass the view of exactly the bytes a callee should see, `&chunk[..n]`, rather than a buffer and a length; and where `n` comes from outside, one `if n <= chunk.len()` proves the slice. A table indexed by a byte's nibble needs no guard: `t[usize::from(b & 15)]` and `t[usize::from(b >> 4)]` into 16 entries are proved, as `t[c & 31]` into 32 is; clamp with `if i < N { i } else { N - 1 }`, which proves `i < N` after it. Iterate a slice or `Buf` by element (`for x in xs`), a byte view `&[u8]` among them.
Some values carry no fact into the index, and are tested again where they are used: an `if` that picks an index on another condition (`let hi = if c { lo } else { n };`, even with `lo` and `n` each in range: `if hi <= b.len() { &b[..hi] }`), and the index a call answers when the callee takes an `Ord` bound (`v.binary_search(&x)`, `binary_search_by_key`), whose call keeps none of the callee's facts; `v.binary_search_by(by)` with `let by = |e| e.cmp(&x);` keeps them.

```weir
fn spaces(b: &[u8]) -> usize {
    let k: usize = 0;
    for i in 0..b.len() { if b[i] == b' ' { k = k +% 1 } }
    k
}

fn fill(b: &mut [u8; 8]) -> usize {
    b[0] = b' ';
    b[2] = b' ';
    b[5] = b' ';
    4
}

fn main() -> usize {
    let chunk = [b'x'; 8];
    let n = fill(&mut chunk);
    if n <= chunk.len() { spaces(&chunk[..n]) } else { 0 }
}

//> outcome: value 2
//> trace:
```

The bound is on the value that indexes, under the name that indexes:

| Kept | Lost |
|---|---|
| `t[x.wrap::<usize>() & 7]` | `t[(x & 7).wrap::<usize>()]`: no fact follows a conversion |
| `let i = x & 7; let j = y & 7;` | `let (i, j) = (x & 7, y & 7);`: nor a tuple |
| `let k = if n < b.len() { n } else { b.len() };`, `if k > b.len() { k = b.len() };` | `min(n, b.len())`, `b.len() -\| n` |
| `t[x % 8]`, `t[b >> 5]` for a `u8` into 8 | `t[k *% 4]` for a `k` below 8: bind the product and test it |

`b.get_range(lo, hi)` answers an `Option` and asks for no fact: `b.get_range(0, n) ?? b` is the first `n` bytes, or all of them.

With `Panic` in scope the surface elaborates an index to its checked form. For the index built-ins that have a proved form, an element of a byte view or an array (`byte_at[Panic]`, `array_get[Panic]`) and a byte view's part `&b[..n]`, native code computes an index the facts prove in range as the proved form, with no compare and no panic path (core.md §1.3): in `fn count(b: &[u8]) -> u64 with Panic`, `b[i]` under `for i in 0..b.len()` has no bounds test in `weir build -O --emit-llvm` (its one `weir_rt_fatal` is the overflow of `t += 1`), while `b[i]` in a function that knows nothing of `i` keeps its `weir_rt_fatal_bounds`. An element of a `Buf<T>` or of another slice `&[T]` under `Panic` is std's checked getter (`index_checked`), which compares the index itself though the facts prove it: `weir build -O` usually removes that compare, and `-O0`, which `weir test --native` builds, keeps it. The same loop with no `Panic` in the row checks and calls no getter that tests, so keep a hot loop over a `Buf` or a `&[T]` in a function without `Panic`.

A helper that computes an index or a length gives its callers its bound, so they index by its result with no test and no `Panic` (reference.md §5.1, rule R-EnsureFact). Write the bound as `ensures`, on a private helper as on a `pub` one: nothing infers it, so `match col_to_idx(c) { Some(i) => WPS[i], None => 0 }` needs no test once `col_to_idx` declares `ensures Some(i) => i < WPS.len()`, and the declaration is a promise the body's next edit must keep. A helper whose body needs a fact of its arguments (`v[i]`, `% m`) writes it as `requires`, and its callers establish it; the diagnostic at the body's site offers the line. An effect op or a trait method declares its `ensures` once, and every handler proves it. std's `pub` helpers do: `decimal_tail` and `hex_tail` answer at most 21 and 16, `c.encode_utf8(buf)` at most 4 and `buf.len()`, `utf8_prefix`, `valid_up_to` and `walk` at most `b.len()`, so `&d[decimal_tail(&mut d, neg, u)..]` and `&b[..utf8_prefix(b)]` are proved. A count inside an `Ok` or a `Some` is promised under a guard, `ensures Some(i) => i < b.len`, which the arm binding the payload assumes (`if let Some(i) = find(b, c) { b[i] }`, `match`, `?`): std's `find_byte`, `v.position(p)`, `v.binary_search_by(f)` (`Ok(i) => i < len`, `Err(i) => i <= len`, on a `Buf` and a slice), `c.to_digit(radix)` and `bits(m)`'s positions (below 64) promise theirs, so `v.remove(i)` or `t[usize::from(d)]` takes no test. A closure literal or a function's name for an argument keeps them (`v.position(|s: &Slot| s.key == k)`), unless the closure assigns or borrows mutably a place of the caller's.

```weir
// The child to descend into: how many keys are at most `k`, at most 8, promised to every
// caller, as a `pub` function's bound must be.
pub fn slot(keys: &[u64; 8], k: u64) -> usize ensures result <= 8 {
    let c: usize = 0;
    for i in 0..8usize { if keys[i] <= k { c +%= 1 } };
    if c <= 8 { c } else { 8 }
}

fn main() -> u32 {
    let keys: [u64; 8] = [2, 4, 6, 8, 10, 12, 14, 16];
    let kids: [u32; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];
    kids[slot(&keys, 9)]
}

//> outcome: value 4
//> trace:
```

Write the bound as the program knows it: a fact term is a parameter's path plus a constant expression, so `ensures Some(i) => i < TABLE.len()`, `requires n <= CAP * 2` and `ensures result <= b.len() - HEADER` need no `const` of their own, and a guard destructures a tuple or struct payload, `ensures Some((_, w)) => w <= 4` (std's `utf8::char_at`), whose facts chain or join with `&&` (`Some((i, j)) => i < j < N`).

A `with` expression's answer is no value of the fact fragment, so `ensures` is not established by returning `with H { f(x) }`, even when `f` promises it. The facts do combine `i <= n` and `i != n` into `i < n`: after `while i <= t.len()`, `if i == t.len() || t[i] == b' '` indexes `t[i]` with no other test.

A count a handler answers is promised on the op, or on a trait's required method, not re-tested at each perform: `std::io::Write`'s `fn write(b: &[u8]) -> Result<usize, ErrorKind> ensures Ok(n) => n <= b.len;` makes every handler prove it, so `write_all` slices `&rest[n..]` with no test. Bind a perform's result with `let` before indexing by it: a perform is no argument the facts read through, since its clause may write what the index's entry fact names.

Two `&mut` into one pool at once take a fact that their indexes differ: `if x == y { return }` before `&mut pool[x]` and `&mut pool[y]` is Rust's `get_disjoint_mut` with the check where the code already knows the answer, so a node is changed in place from another, never copied out and back (reference.md §3.7, core.md R-Disjoint clause 3). `x < y` or `y == x + 1` serve as well; assigning `x` or `y` another value between the test and the borrows loses the fact. The pool is a `Buf` or a slice: an array's elements are one place to the checker. Two halves written at once, around a cut, are `std::slice`'s `split_at_mut`: `let p = s.split_at_mut(mid);` then `p.0[i]` and `p.1[j]` (a destructuring `let (l, r) = …` is refused today).

```weir
use std::buf::{Buf};

struct Node: copy {
    len: usize,
    keys: [u64; 4],
}

// Moves the upper half of node `x` into node `y` of the same pool, in place.
fn split(pool: &mut Buf<Node>, x: usize, y: usize) with Panic {
    if x == y { return };
    let l = &mut pool[x];
    let r = &mut pool[y];
    for i in 2..4 {
        r.keys[i - 2] = l.keys[i];
        l.keys[i] = 0;
    }
    r.len = 2;
    l.len = 2;
}

fn main() -> u64 with Alloc, Panic {
    let pool: Buf<Node> = Buf::new();
    pool.push(Node { len: 4, keys: [1, 2, 3, 4] });
    pool.push(Node { len: 0, keys: [0; 4] });
    split(&mut pool, 0, 1);
    let r = &pool[1];
    r.keys[0] + r.keys[1]
}

//> outcome: value 7
//> trace:
```

A range with no end takes any base, `&buf.as_bytes()[a..]` and `&rows[i][..]` too: a base that is no path of names and fields is bound once before the statement, as the operand of `&` is.

Every halt with a message is a perform of `Panic` (a checked form without it in scope is `S-Cap`), a `requires` is a fact the caller proves before the call, never a run-time test, and `loop {}` is the only stop that needs no capability.

## 5. A type's common values and operations live on the type

A value written at several sites, such as a zero, is an inherent `const`; an operation over all of a struct's fields is a method. Callers then read `Counts::ZERO` and `total.add(&c)`. A table is a `const` too, an array of numbers, `Str`s, tuples or `forget` structs (`const NAMES: [Str; 4] = […]`), read as `NAMES[i]` or `for n in &NAMES`, never a function whose `match` returns each entry: native code reads it in place. `&NAMES` lasts as long as the program, so a struct or a function's answer holds the table's borrow (`rows: &[Row]`, `fn pick(k: Kind) -> &[Row] { match k { Kind::A => &A_ROWS, Kind::B => &[] } }`), not a copy. A `const` only one function reads stands among its statements, and one a `match` compares with is the arm's pattern (`LF | CR => …`), not a guard `x if x == LF`. A `const` calls its own package's functions with no mark; a library writes `pub const fn` on what its users' constants are meant to call (a constructor of a `forget` value, an arithmetic helper), since dropping the mark later breaks them (reference.md §5.10). std's integer methods and `Option`'s are marked, so a table's entry is `u8::try_from(k).unwrap_or(0)`, not a `match` of its own.

```weir
struct Counts: forget copy {
    lines: usize,
    words: usize,
}

impl Counts {
    const ZERO: Counts = Counts { lines: 0, words: 0 };

    fn add(&mut self, o: &Counts) {
        self.lines +%= o.lines;
        self.words +%= o.words;
    }
}

fn main() -> usize {
    let total = Counts::ZERO;
    let one = Counts { lines: 1, words: 3 };
    total.add(&one);
    total.add(&one);
    total.lines +% total.words
}

//> outcome: value 8
//> trace:
```

A field whose value is the same at most sites declares it as a default (`retries: usize = 3`, reference.md §5.2), and each literal writes only what differs: `Options { port: 80 }`, or `Flags {}` when nothing does. A default is a `const` evaluated in the struct's module, so a starting value that owns memory (`Box`, `String`, `Buf`) or performs an effect stays a constructor function, and a field every literal must think about gets no default, so leaving it out stays an error (`W-Arity`).

A struct of one or two values whose names would say nothing is a tuple struct (reference.md §5.2): a newtype, `struct Meters(pub f64): copy;`, gives a number a type of its own at no cost, is built `Meters(x)` with no `new` to write, and is read `m.0` or taken apart `let Meters(x) = m;`. Name the fields once a reader would ask which is which.

A `copy` struct holding a reference (a view) gives its methods `self`, not `&self`: a `&self` method's answer borrows the receiver local, so a function cannot return it (R-Escape), while a `self` method's answer borrows what the field borrows.

## 6. Tests: `expect` for steps, `std::test` for checks

A test's setup steps are `.expect("what failed")`, on an `Option` as on a `Result`; on a `Result` the halt shows the error after the message, by `Debug` as Rust's does (`what failed: NotFound`), so an error type of your own gets `impl Debug for E = DeriveDebug;`. Its checks are `std::test`'s, which show both sides by `Debug` when they fail (`"a b"` quoted, `b"a\n"` escaped): `assert_eq(got, want)`, one per compared value, never one check over an `||`, so a failure names the side that broke; `assert_ok(r)`, `assert_err(r)` and `assert_some(o)`, which check the shape and answer the payload, so the test goes on with it; `assert_contains` for a byte view inside another, and `assert_near` for floats; `assert_no_alloc(|| …)` where the point is that nothing is allocated, and `each_alloc_refused(make, op, check)` where what a failed allocation leaves must hold; `assert(c, "m")` for the rest. Bytes that hold text compare as `assert_eq(debug_str(got), debug_str(b"want"))` (`std::debug`), so a failure shows them as strings rather than byte strings. A test helper states its invariants the same way, and a type of your own compared by `assert_eq` gets `impl Debug for T = DeriveDebug;`. `assert_eq` drops its operands, so a function with no `Free` in its row (one generic over a region), or one that uses the values after the check, writes `assert_eq_ref(&got, &want)`. `expect_panic` is for code that must panic. The property a `main` hands to `weir explore` stays a `Panic.panic("…")`: its message is what the search reports.
`expect_panic` installs a `raise` panic handler. A function that an unwinding panic would break, by a linear value held across an index or a `tail` clause that panics, publishes `Panic {panic: terminal}` in its interface, and a test of its panic is `R-Bound`. `with Panic {panic: raise}` promises the opposite, as `Buf::split_off_checked` does, and the body is held to it. A `pub` function that writes `unsafe`, or reaches a private function or a handler of its file that does, publishes `terminal` until it promises `raise`: the checker cannot see storage freed before the panic and written after it, so its author looks for that first. The callback has `Panic` alone in its row: an `assert_ok`, `assert_err` or `assert_none` inside it gets its `Free` from an arena of its own (`let a = arena(); with a { … }`).

```weir
use std::test::{assert, assert_eq, assert_err, assert_ok, expect_panic};

fn parse(b: &[u8]) -> Result<usize, Str> {
    if b.len() == 0 { return Err("empty") };
    let n: usize = 0;
    for i in 0..b.len() {
        let c = b[i];
        if !(c in b'0'..=b'9') { return Err("not a digit") };
        n = n *% 10 +% usize::from(c -% b'0');
    }
    Ok(n)
}

#[test]
fn parses_digits() with Panic, Free {
    let n = assert_ok(parse(b"42"));
    assert_eq(n, 42);
    assert_eq(assert_err(parse(b"")), "empty");
    assert(parse(b"4x").is_err(), "4x parsed");
}

#[test]
fn unwrap_of_an_error_panics() with Panic {
    let m = expect_panic(|| parse(b"x").expect("x parses"));
    assert(m == "x parses", "another message");
}

//> test parses_digits: ok
//> test unwrap_of_an_error_panics: ok
//> 2 tests: 2 passed, 0 failed
```

`weir test` interprets each test as a run of its own, under the interpreter's monitors and a fuel of one million steps (`--max-fuel <n>` raises it); a loop pays a step an iteration, so a test over a full-size input runs out and ends `inconclusive`, its line naming `weir test --native`. `weir test --native` builds each test at `-O0` and runs it compiled, with no fuel, none of the interpreter's monitors (a failed bounds check or an overflow still panics) and on the host's files rather than the interpreter's overlay, so a test that writes leaves its files behind: keep a full-size test full-size and run it there, rather than shrinking it to fit, and keep small cases under `weir test`, where the monitors watch every step.

Rows of inputs and answers are a table, `each_row(&[("1", Some(1)), ("x", None)], |&(text, want)| assert_eq(parse(text), want))`: every row is checked, and a failure names each that failed, where a helper called once a row stops at the first and is named by its own line. A loop over sizes compares the size too, `assert_eq((n, parse(&b[..n])), (n, None))`, so that a failure says which. A text is compared by `assert_text(&x, "…")`, which formats `x` itself, so no `String` is made for it; one of more than a few lines by `assert_lines(&x, "…")`, written as it looks, from the line after the quote on, its margin not of the text. A whole program is run by `std::program::ran(args, input, || run())`, `run` being all that `main` does, and each of its error paths by `std::sim::each_fault`.

## 7. Rows name effects; the top chooses handlers

Use `with H;` when the rest of the block runs under `H`. Keep braces where a handler must finish before the next statement: `with Scope(open()) { fork(|| work()) }; joined()` waits before `joined()`, whereas `with Scope(open()); fork(|| work()); joined()` does not.

A function lists in its row the effects it performs (`with Fs`, `with Log`), never the handler that will serve them, and it installs no handler for its caller's sake. The handler is chosen once, where the policy is known: `main` (`with Blocking { … }` in examples/wc.weir), a test (`with MemFs(slots()) { … }` in the same file), a server's setup. The same function then runs under each.

What is drawn once is drawn in `main` and passed in. A map whose keys a client or another's file chooses takes hash secrets no one can guess, `let seen = with OsRandom([0; 256], 0) { HashMap::new_randomized() };`; code given the map needs no `Random`, which beside `Fs` or `Net` it could not have (`OsRandom` keeps its bytes in a field, so a task that moves between threads may not use it: R-Bound).

```weir
effect Log {
    fn log(m: Str);
}

handler Trace for Log {
    fn log(m) {
        event(m)
    }
}

handler Quiet for Log {
    fn log(_) {}
}

fn work(n: Int) -> Int with Log {
    log("working");
    n *% 2
}

fn main() -> Int {
    let a = with Trace { work(1) };
    let b = with Quiet { work(2) };
    a +% b
}

//> outcome: value 6
//> trace: working
```

An operation is `tail` unless its effect declares otherwise: the clause answers and the operation returns, so the clause may not abort. A clause that allocates can abort wherever the `Alloc` it uses may fail, and a bare `Alloc` in a `pub fn`'s row or in a callback's type stands for every kind of allocator, fallible ones included: a handler whose clause grows a `Buf` there is ``error[R-Bound]``, naming the operation to declare `fallible fn` (or the row to narrow to `Alloc {alloc: tail}`). Declare it `fallible` when any handler of it allocates; a private function whose `Alloc` comes from `main`'s needs neither, as §11's `Record` shows. A handler field a clause writes is declared `mut`: an assignment through it (`*self.total +%= v`, `self.best[i] = d`) or an `&mut` of what it points to. A method call that writes through an `&mut` field (`self.out.push(v)`) only reads the field, so it stays unmarked, and marking it is ``warning[S-UnusedMut]``. `Sum` and `Keep` are one of each, under a `pub fn`:

```weir
use std::buf::{Buf};
use std::string::{println};

effect Note {
    // `fallible`: `Keep`'s clause allocates, and a bare `Alloc` may fail.
    fallible fn note(v: Int);
}

// Adds each note to a total: the clause writes the field's target, so the field is `mut`.
handler Sum(mut total: &mut Int) for Note {
    fn note(v) {
        *self.total +%= v
    }
}

// Keeps each note: a method call through the field needs no `mut`.
handler Keep(out: &mut Buf<Int>) for Note with Alloc {
    fn note(v) {
        self.out.push(v)
    }
}

fn work() with Note {
    note(20);
    note(22);
}

// The notes `work` makes, kept, and their total.
pub fn notes() -> (usize, Int) with Alloc {
    let (out, total): (Buf<Int>, Int) = (Buf::new(), 0);
    with Keep(&mut out) { work() };
    with Sum(&mut total) { work() };
    (out.len(), total)
}

fn main() with Alloc, Stdout {
    let (n, total) = notes();
    println(f"{n} notes, total {total}")
}

//> 2 notes, total 42
//> outcome: value ()
//> trace:
```

A capability is the one in scope where code is *written*. A closure handed to a function performs on the handlers around the closure, so installing one around the call changes nothing in it: in `fn each(f: fn(Int)) { with Skip { f(1) } }` the `Skip` never runs, which `S-UnusedHandler` says at the `with`. Where the callee is to supply the effect, its callback's type names it, `f: fn(Int) with Refuse`, and the closure then performs on the `Skip`; where one caller's handler should decide, the loop is written at the caller, under its handler.

```weir
effect Refuse {
    raise fn refuse(why: Str);
}

// Ends the item that refuses, and only that one.
handler Skip(mut skipped: &mut Int) for Refuse -> Unit {
    fn refuse(why) {
        event(why);
        *self.skipped +%= 1
    }
}

// Runs `f` on each of `xs`; an item it refuses is skipped. How many were.
fn each(xs: &[Int], f: fn(Int) with Refuse) -> Int {
    let skipped = 0;
    for &x in xs { with Skip(&mut skipped) { f(x) } }
    skipped
}

fn main() -> Int {
    each(&[1, -2, 3], |x| { if x < 0 { refuse("negative") } })
}

//> outcome: value 1
//> trace: negative
```

A handler that changes some operations of an effect and leaves the rest to the one outside it writes a clause for the first and `..c` for the others (`c` its row's capability, reference.md §6.5); `cont k` is for a clause that keeps its caller waiting past its own end, resumes it elsewhere or never.

```weir
effect Store {
    once fn read(k: Int) -> Result<Int, Int>;
    once fn write(k: Int, v: Int) -> Result<Unit, Int>;
    once fn sync() -> Result<Unit, Int>;
}

handler Memory(mut v: Int): shared for Store {
    fn read(_k) {
        Ok(self.v)
    }
    fn write(_k, v) {
        self.v = v;
        Ok(())
    }
    fn sync() {
        Ok(())
    }
}

// The write that finds `left` at 0 fails; everything else is the outer `Store`'s.
handler FailWrite(mut left: Int): shared for Store with Store {
    fn write(k, v) {
        self.left -%= 1;
        if self.left < 0 { return Err(28) };
        write(k, v)
    }
    ..Store
}

fn main() -> Int {
    with Memory(0);
    with FailWrite(1);
    let first = write(1, 5).is_ok();
    let second = write(1, 6).is_ok();
    if first && !second && sync().is_ok() { read(1).unwrap_or(0) } else { -1 }
}

//> outcome: value 5
//> trace:
```

A sandbox, which must decide about every operation, writes every clause, so that an operation added to the effect later is an error there. A test that cuts the power or fails at each file operation in turn uses `std::sim::every_cut` and `failing`, not a handler of its own.

A `tail` clause performs its op itself and passes the answer on: a call of a function whose row names an effect, even one whose ops are all `tail` (`Journal.key()`), fails R-Conform in the clause ("edges {S} escape").

## 8. Bytes are literals

A path, a message or a file's contents is a byte string literal, `b"ping"`, which is a `&[u8]`, and one byte is a byte literal, `b'0'`, not its code `48u8`. A word the code dispatches on is matched by its literal, `match cmd { b"scan" => …, b"loop" | b"spin" => …, _ => … }` (a `Buf<u8>` or `String` as `cmd.as_bytes()`), never a chain of `if cmd == b"scan" { return … }`; a prefix it strips is an arm of the same `match`, `[b'*', n @ ..] => …`, never a `strip_prefix` before it, and the literals and the slice patterns are one `match`, whose coverage sees both. A buffer that must be owned or written to is an array literal, `[b'p', b'o', b'n', b'g']` or `[b'k'; 1]`, not a zeroed array filled one index at a time, and it is annotated (`let reply: [u8; 4] = …`) where `&reply` is passed as a `&[u8]`: one bound by a `let` without a type is an `[Int; N]` of its numbers, and `&r` of it is ``W-Type: expected `&[u8]`, found `&[Int; 2]` ``. A literal written at the call takes the parameter's element type, `f(&[1, 2])` for an `&[u32]` and `f(&["-n"])` for an `&[Str]`, and holds variants of literals as they are, `run(&init, &[Push(1)])`, `&[Push(-1)]`; one whose payload reads a local or calls a function after another borrowed argument (`run(&init, &[Push(k)])`) is ``W-Type: only places can be borrowed``: bind it first, `let ops = [Push(k)];`. A binary frame is appended to a `Buf<u8>` with `std::wire`'s `put_u32_le`, `put_varint`, `put_bytes`, and read back field by field with a `wire::Cursor`, never a hand-written `put_u64` over `store_le` or a `get_u64(b, &mut at)` that tests the length itself; `store_le` into a zeroed array stays for a header filled in after its body (`examples/raft/wal.weir`'s `finish`).

```weir
fn op(w: &[u8]) -> usize {
    match w {
        b"ping" => 1,
        [b'+', n @ ..] => 10 +% n.len(),
        _ => 0,
    }
}

fn sent(b: &[u8]) -> usize {
    b.len()
}

fn main() -> usize {
    let reply: [u8; 4] = [b'p', b'o', b'n', b'g'];
    let one = [b'k'; 1];
    sent(b"ping") +% sent(&reply) +% sent(&one) +% op(b"ping") +% op(b"+ab") +% op(b"x")
}

//> outcome: value 22
//> trace:
```

A byte view's helpers are its methods, as Rust's `[u8]`'s are: `b.trim().lines()`, `w.strip_prefix(b"[")?`, `a.parse_u64()`, `line.split_once(b'=')`, written on a `&[u8]`, a `[u8; N]`, a range `b[lo..hi]` or a `Buf<u8>` alike; they are `std::bytes`' functions, and need no `use`. They are a fallback: a method of the receiver's type or of a trait of yours at it wins, and a name a slice also has means the slice's, as in Rust: `b.contains(&x)` is the element test, `b.get(i)` an `Option<&u8>`, and `v.starts_with(b"GET")` the byte prefix on a `Buf<u8>` as on a view (decision 14974). A `String` or `Str` reaches its bytes' through `s.as_bytes()`, its own `find`, `split` and `lines` being text's. Where a `&[u8]` is taken, a `Buf<u8>`'s bytes are `&v[a..b]` or `&v[..]`, not `v.as_bytes()` spelled out.

```weir
use std::buf::{Buf};

fn key(line: &[u8]) -> &[u8] {
    match line.split_once(b'=') {
        Some((k, _)) => k.trim(),
        None => line.trim(),
    }
}

fn main() -> usize with Alloc {
    let text: &[u8] = b"a = 1\nbb = 2\n";
    let n: usize = 0;
    for l in text.lines() { n +%= key(l).len() };
    let v: Buf<u8> = Buf::new();
    v.extend_from_slice(b"x=y");
    n +% key(&v[..]).len()
}

//> outcome: value 4
//> trace:
```

## 9. Bytes are scanned by `std::scan`

Finding, counting or skipping bytes is a call of `std::scan` (`find`, `find2`, `find3`, `find_lt`, `find_class` for a set of bytes, `skip_while`, `count`), not an index loop: the call is vector code at every length, at the widest level the CPU has, and needs no `Panic`; a kernel of your own that declares `Isa` and runs many searches calls their `_in` forms (`find_in`, …) under its one `Widest`. A scan that keeps state from byte to byte (a quoted field, an escape) is `for blk in blocks(b, from, fill)` over 64-byte blocks, each test a `u64` mask (`blk.eq(b',')`, byte `k` at bit `k`), with `Quotes` and `Escapes` carrying the state across blocks; `examples/wc.weir` and the tutorial's lesson on scanning are written this way. Line-oriented input is `for l in b.lines()` (`std::bytes`), not a `rest.split_once(b'\n')` loop or a block loop of your own: the cursor keeps each block's `\n` mask from line to line, so a block of short lines is loaded once; the offsets of another byte, one at a time, are `for i in find_all(b, from, c)`. A `Simd` of your own is for a kernel std lacks, and then in the forms that need no `Panic` and no memory: `Simd::<u8, 32>::load(b, i)` straight from the byte view under the loop's bound, `v >> 4` for a nibble, a table as a `const` byte array through `Simd::from_array`, `v.lookup16(t)` for the lookup, `v.bitcast::<Simd<u16, 16>>()` to read the same bytes at another lane width (`std/base64.weir` is the worked example). A search for a string rather than a byte is a method of the byte view (`b.find(p)`, `b.rfind(p)`, `b.count(p)`, `b.find_any(set)`, `b.split_str(sep)`, `b.strip_prefix(p)`), `std::bytes`' functions built on `std::scan::find`, and on text the same names are methods of `Str` and `String`; whether `p` occurs at all is the function `std::bytes::contains(b, p)`, since `b.contains(&x)` is Rust's element test. Their index comes inside an `Option`, which an `ensures` cannot bound yet, so take the piece you want from the method that answers it (`b.split_once_str(sep)`, `b.strip_prefix(p)`, `b.rsplit_once(c)`) rather than slicing by the index, or bind the index under a match guard, `Some(i) if i <= b.len() => &b[..i]`.

A block loop that reads whole blocks guards `Block::load` with `if 64 <= n && j <= n - 64` and calls `Block::load_tail` only past it, as `std::scan`'s own kernels do: `load_tail` is not inlined at `-O`, so calling it for every block costs a call and a 64-byte copy each time. An inline hint (§30) does not change this: std's `load_tail` carries none, since `#[inline(always)]` on it, which made the unguarded loop as fast as the guarded one, saved 4.9% instructions a match on bench/regex literal-en `count` and cost 1.7% on `count-spans`; and a hint on a function of yours that calls it inlines yours, not `load_tail`.

```weir
use std::scan::{count, find};

fn fields(line: &[u8]) -> usize {
    count(line, 0, b',') +% 1
}

fn main() -> usize {
    let line = b"id,name,email";
    fields(line) +% find(line, 0, b',')
}

//> outcome: value 5
//> trace:
```

A count or compare over a column of words (a B+tree node's keys) is a scalar loop, `for i in 0..N { if keys[i] < k { c +%= 1 } }`: it has no branch per key, it is the fastest form at the x86-64 baseline, and LLVM vectorizes it wherever a wider instruction set is allowed. Write `Simd` lanes yourself only in a function declaring `Isa` (or a feature token, `with Avx2`), since a `Simd<u64, 8>` compare has no SSE2 instruction and costs 1.8× the scalar loop at the baseline (docs/research/tree-spike.md, gap 1). To use the widest instructions the CPU running the program has, declare `Isa` on the kernel and every function its hot path calls, helpers included, and install `Widest` once, above the loop: `with Widest { count(hay, needle) }`. It needs no `Cpu` in the row, never halts, and a default `weir build -O` compiles the kernel at x86-64-v3, at x86-64-v2 and at the baseline, picking one where the `with` runs. Never install it per call inside the loop: a function compiled for a level is not inlined into code without it, so each candidate pays a call (bench/cpu's `each` rows, 12% more instructions). Where the best algorithm differs by level (a `lookup16` is one `pshufb` from x86-64-v2 and sixteen selects below), match `Isa.level()` inside the kernel, `match Isa.level() { IsaLevel::Baseline => by_compares(b), _ => by_shuffles(b) }`: each instance keeps one arm, and both owe the same value (docs/systems.md §18.4 "A kernel chosen by level"). Dispatch through `Cpu` only where the kernel needs a feature `Widest` does not try (`Avx512`): `if Cpu.avx2() { with HasAvx2 { with Wide { run() } } } else { with Narrow { run() } }`, `Wide` a handler holding `Avx2` and `Narrow` one holding nothing, every function on the hot path declaring the effect (docs/systems.md §18.4; bench/tree/README.md, "The dispatch").

```weir
fn below(v: Simd<i64, 4>, k: i64) -> Int with Isa {
    let ones = v.simd_lt(Simd::splat(k)).select(Simd::splat(1), Simd::splat(0));
    Int::from(ones.reduce_wrapping_add())
}

fn main() -> Int {
    let v = Simd::<i64, 4>::splat(1).with_lane(1, 5).with_lane(2, 9).with_lane(3, 3);
    with Widest { below(v, 4) }
}

//> outcome: value 2
//> trace:
```

A function with no capabilities that a feature-holding instance and a baseline one both call is compiled once, at the baseline, and LLVM inlines it into neither past its size threshold: bench/tree's `split` copies 256 bytes through a libc call where AVX2 code stores `ymm` registers (decision 9479). Declare `Isa`, or the dispatch's effect, on every function the hot path calls, helpers included. An inline hint on the helper is not the fix: `#[inline(always)]` on `split` inlined it into the AVX2 `insert`, whose copy became `ymm` stores, and saved 4.8% instructions an insert but cost 6–18% more cycles at 2^24 keys.

Under `weir run` and `weir test` the interpreter's fuel is not the machine's steps (`weir test` gives each test a million): `std::scan::find` over a run of one to ten bytes costs more fuel than the scalar loop, so a short header is scanned by the loop (decision 14573).

A call's `ensures` does not reach past the `with Widest { … }` around it: `match with Widest { rfind_in(b, e, c) } { Some(i) => … }` knows nothing of `i`, so restate the bound the code needs by a guard (`if i < b.len()`), as `std::scan::rfind_far` does.

## 10. Shared owned data changes behind a `Mutex`

What storage reached through an `&`, an `Rc`, an `Arc`, a `Ref` or a `shared` receiver's state owns (a `Box`, a `Vec`, an inner `Rc`, a `dyn` closure) is never written in place there: another copy of the handle, or another clause, may hold a borrow into it that the write would free (W-Type clause 21, decision 7750; reference.md §2.5). Pick the form by what changes. An owner that is replaced while it is shared sits in a `Mutex` and changes in `with_lock`, as `refresh` does below: readers go through `with_lock` too, so none holds a borrow across the change. A value that needs no owner of its own stays inline and is written in place, as `hits` is through the `Rc` copy `d`. An owner only one holder changes is reached exclusively: a `&mut self` method (`Slot::set`), or a handler whose state changes declared without `shared`. Borrowing into a shared owner without changing it (`fn peek(&self) -> &Int` over a `Box<Int>` field) stays allowed; it is the replace that moves to one of these forms.

```weir
struct Cache {
    cur: Mutex<Box<Int>>,
    hits: Int,
}

impl Cache {
    fn peek(&self) -> Int with Lock {
        self.cur.with_lock(|b| **b)
    }

    fn refresh(&self, v: Int) with Alloc, Lock {
        self.cur.with_lock(|b| { *b = Box::new(v) });
    }
}

struct Slot {
    cur: Box<Int>,
}

impl Slot {
    fn set(&mut self, v: Int) with Alloc {
        self.cur = Box::new(v);
    }
}

fn main() -> Int with Alloc, Lock {
    let c = rc(Cache { cur: mutex(Box::new(1)), hits: 0 });
    let d = rc_clone(&c);
    let a = c.peek();
    d.refresh(2);
    d.hits +%= 1;
    let s = Slot { cur: Box::new(3) };
    s.set(4);
    a +% c.peek() +% c.hits +% *s.cur
}

//> outcome: value 8
//> trace:
```

A `Mutex`'s payload is taken out with `std::default::take`, which leaves an empty one: `let words = total.with_lock(|t| take(t));` after a scope whose tasks filled it.

## 11. A handler lends the state it writes inward

No borrow of state that a clause or `finally` may write leaves its clause (R-HandOut clause 8). An operation's result, or a `resume` value, borrows the state only through an *unwritten* field: one not declared `mut`, plain through shared borrows (no `Mutex` payload, no handle's target, no `Atomic` of a `Ptr`), and of a type that reaches no `&mut` at any depth. A field `h: &mut Int` is written even without `mut`: its clauses write through it, another operation or `finally` may do so while a borrow is out, and an `&mut` handed out lets the code performing the operation store through it a borrow that dies before the handler does. `&*self.h` or `&mut *self.h` as a result is ``error[R-HandOut]`` at the clause. So an operation hands out one of three things: the borrow an unwritten field holds, a copy, or nothing, the state lent inward to a callback.

A handler that only reads the caller's storage holds `&T` and returns the borrow its field holds. That borrow points at the caller's `n`, not into the handler's state, so nothing of the state is lent and the result outlives the `with`.

```weir
effect Look {
    fn look() -> &Int;
}

handler Reader(r: &Int) for Look {
    fn look() {
        self.r
    }
}

fn main() -> Int {
    let n = 4;
    let p = with l = Reader(&n) { l.look() };
    *p
}

//> outcome: value 4
//> trace:
```

A field of the handler's own that nothing writes (`cap: Int`) is lent by `&self.cap` too, but that borrow is of the state: it ends with the `with`, and while it lives the handler's next operation is ``error[R-Loan]`` unless the handler is `shared` (§13's `limit`).

Where the caller needs to see or change state the handler writes, the operation takes a callback and hands it the borrow: `peek(f: fn(&Int) -> Int)` reads, `poke(f: fn(&mut Int) -> Int)` changes in place, and the operation's result is the callback's. The callback's type keeps the borrow inside the clause. Rust's twin, a `&mut self` method returning `&mut` into `self`, is ordinary there; a handler lends as Rust's `LocalKey::with` does, or a `RefCell` borrow scoped to a closure.

```weir
effect Cursor {
    fn peek(f: fn(&Int) -> Int) -> Int;
    fn poke(f: fn(&mut Int) -> Int) -> Int;
}

handler Over(h: &mut Int) for Cursor {
    fn peek(f) {
        f(self.h)
    }
    fn poke(f) {
        f(self.h)
    }
}

fn main() -> Int {
    let n = 1;
    let v = with c = Over(&mut n) {
        let a = c.peek(|x: &Int| *x +% 1);
        let b = c.poke(|x: &mut Int| {
            *x +%= 10;
            *x
        });
        a +% b
    };
    v +% n
}

//> outcome: value 24
//> trace:
```

Where the value is small, the operation returns a copy, as `Cell::get` does:

```weir
effect Tally {
    fn get() -> Int;
    fn bump();
}

handler Count(mut n: Int) for Tally {
    fn get() {
        self.n
    }
    fn bump() {
        self.n +%= 1
    }
}

fn main() -> Int {
    with t = Count(1);
    let a = t.get();
    t.bump();
    a +% t.get()
}

//> outcome: value 3
//> trace:
```

Two things have none of these forms. A region owner held in handler state (an arena, a pool) cannot be given to the code performing the operation: returned as a borrow or by value it is ``error[R-HandOut]``, and a callback handed `&mut` to it cannot take it out (``error[W-ClosureBorrow]``: a closure returning a borrow of what it is handed is called by name only). A callback changes what it is handed in place, and may `replace` a heap owner such as a `Buf`; a region owner stays where it is. So the caller owns the arena from the start (`let ar = arena(); with ar { … }` around the code that allocates in it), or the handler allocates in it itself and destroys it in its own clauses or `finally`. And a generic handler cannot lend a field whose type is its type parameter: `fn get() -> &T` answered by `&self.v` in `handler Hold<T>(v: T)` is ``error[R-HandOut]``, since `T` may reach an `&mut`. Return a copy under `T: copy` (`fn get() -> T`, its body `self.v`), or lend inward (`fn see(f: fn(&T) -> Int) -> Int`, its body `f(&self.v)`).

A handler that writes the caller's storage holds `&mut T` and may use a capability of its own row on it: `Record` grows the caller's `Buf` in a clause through the `Alloc` its row names. That instance was made before the `with`, which hands `&mut seen` beside it as a call hands its arguments, so the two are distinct storage (R-Loan clause 27); an instance in the row whose state borrows `seen` is `error[R-Loan]` at the `with`.

```weir
use std::buf::{Buf};

effect Note {
    fn note(v: Int);
}

handler Record(out: &mut Buf<Int>) for Note with Alloc {
    fn note(v) {
        self.out.push(v)
    }
}

fn work() with Note {
    note(1);
    note(2);
}

fn main() -> usize with Alloc {
    let seen: Buf<Int> = Buf::new();
    with Record(&mut seen) {
        work();
    };
    seen.len()
}

//> outcome: value 2
//> trace:
```

## 12. An `&mut` used again inside an argument is written in place

A call takes its `&mut` arguments once the later ones are values (surface.md §5 "Order"), so `put(b, put(b, 1))` runs the inner call to its end, then the outer one, and `cx.rows.push(cx.fresh())` and `self.keep(self.next())` need no `let` before them. Rust refuses each (E0499) but the ones that only read, `v.push(v.len())`. A `let` is for a value used twice, or for an answer that borrows from what the call writes, `let r = cx.row(i);`, which no order makes good: ``error[R-Loan]``.
A value that holds a borrow and also owns memory (an enum with a `Long(&[u8])` and a `Value(Buf<u8>)` variant, as a parser's argument) is used again where it is dropped, at the end of its scope: a write to what it borrows before then is ``error[R-Escape]: `x` depends on the shape of `p` it was borrowed from``, even after its last written use, which Rust accepts. End its scope first, `{ let x = p.next(); … }`, then write.

```weir
fn put(b: &mut Int, v: Int) -> Int {
    *b +%= v;
    *b
}

fn twice(b: &mut Int) -> Int {
    put(b, put(b, 1))
}

fn main() -> Int {
    let n = 1;
    twice(&mut n)
}

//> outcome: value 4
//> trace:
```

## 13. A `shared` handler's `mut` field is a cell: copy out, change, store back

Every operation of a `shared` handler may write its `mut` fields in place, so no clause borrows one (R-SharedState clause 8, design decision 87): `&self.n`, `&mut self.n` or `&self.v[0]` there is ``error[R-SharedState]``, as Rust gives no borrow into a `Cell<T>`. Read the field by copy and write it by assignment or `replace`; a `copy` struct field changes as a `Cell<Span>` does, copied out, changed and stored back, as `widen` does below. A field not declared `mut` is frozen, so an operation may lend it (`limit`) and its borrow outlives the operations that change the cells. A handler that must lend the state it changes, `shared` or not, lends it inward to a callback (§11).

```weir
struct Span: copy {
    lo: Int,
    hi: Int,
}

effect Track {
    fn limit() -> &Int;
    fn widen(by: Int) -> Int;
}

handler Tracker(cap: Int, mut span: Span): shared for Track {
    fn limit() {
        &self.cap
    }
    fn widen(by) {
        let s = self.span;
        s.hi +%= by;
        self.span = s;
        s.hi -% s.lo
    }
}

fn main() -> Int {
    with Tracker(10, Span { lo: 1, hi: 2 });
    let c = limit();
    let w = widen(3);
    *c +% w +% widen(1)
}

//> outcome: value 19
//> trace:
```

## 14. Pass the reference you hold: a call weakens it

An argument of type `&mut T`, `&Box<T>` or `&mut Box<T>` goes to a parameter declared `&T` (or `&mut Box<T>` to `&mut T`) as it is: the call elaborates the reborrow `&*x` or `&**x` (surface.md §8, decision 8950), so the reader sees the value passed, not the pointer arithmetic. A `let` with a declared `&T`, a `return`, a struct field, a variant's payload and an assignment to a `&T` place weaken it too. Write `&*x` only for a parameter that is a bare type parameter, a `let` with no written type, and the tail of an inner block.

```weir
enum Expr {
    Num(Int),
    Add(Box<Expr>, Box<Expr>),
}

fn eval(e: &Expr) -> Int {
    match e {
        Num(n) => *n,
        Add(a, b) => eval(a) +% eval(b),
    }
}

fn bump(e: &mut Expr) {
    if let Num(n) = e { *n +%= 1 }
}

fn step(e: &mut Expr) -> Int {
    if let Add(a, _) = e { bump(a) };
    eval(e)
}

fn main() -> Int with Alloc {
    let e = Add(Box::new(Num(1)), Box::new(Num(2)));
    step(&mut e)
}

//> outcome: value 4
//> trace:
```

A method's unannotated reference parameters share its receiver's region (R-Home: "argument 1 fixes the ambient region of this call"), so an API that takes a scratch value from another region than the receiver's writes `in s` on that parameter.

## 15. Destruction a limited section cannot run waits in a `Reclaimer`

Code within `realtime` cannot destroy a value that frees: a `destroy`, an implicit drop and a `Some(v)` left unmatched all run the destructor, which performs the heap's `Free`, outside the limit's ground (`error[R-BoundSupply]`). Retire the value instead into a `std::retire::Reclaimer<T>` made before the limited code runs: `Reclaimer::new(n)` allocates its `n` slots then, `retire` moves a value into one with an empty row (a compare, the copy and a count), and the code outside the limit calls `reclaim`, which runs the destructors there, in the order they were retired, with the `Free` in scope there. A function that retires takes `&mut Reclaimer<T>`, the code that owns the reclaimer reclaims, and a reclaimer holds one type in one region, so a second type gets a second reclaimer. Size it for what one period retires, and say what a full one means where you retire: `retire_or_abort` halts; `if let Some(v) = dead.retire(x) { … }` keeps the value, or `forget`s a `forget` one.

```weir
use std::retire::{Reclaimer};

struct Voice: destruct {
    samples: Box<Int>,
}

fn swap(cur: &mut Voice, next: Voice, dead: &mut Reclaimer<Voice>) within realtime with Process {
    dead.retire_or_abort(replace(cur, next))
}

fn main() -> Int with Alloc, Free, Process {
    let dead: Reclaimer<Voice> = Reclaimer::new(2);
    let cur = Voice { samples: Box::new(0) };
    for i in 1..=4 {
        swap(&mut cur, Voice { samples: Box::new(i) }, &mut dead);
        if dead.len() == dead.capacity() {
            event("reclaim");
            dead.reclaim()
        }
    }
    let last = *cur.samples;
    destroy dead;
    destroy cur;
    last
}

//> outcome: value 4
//> trace: reclaim, reclaim
```

A limited section unwraps a `Result` through `Option`: `r.ok().unwrap()` or `r.ok().expect("m")`, or a `match`. `Result`'s own `unwrap` and `expect` run the error's `Debug` impl to show it in the halt, which may diverge, so in `realtime` code they are `R-Residual`, and in a `terminal` clause `R-Conform`.

Code within `realtime` or `nopause` must not pause, and only what it may do counts: reading `Instant::now()` under a plain `with Clock` is fine, though the effect also has `sleep`. A limited function that does sleep asks for a clock that answers at once, `with Clock {sleep: tail}`, which `SimClock` is.

## 16. A struct holds a closure as `Box<dyn Fn(…)>`, built from the closure

A field that holds a callback is `Box<dyn Fn(A) -> R>` (`FnMut` for one that writes what it captures), written as in Rust: the struct literal gives it the closure itself or `Box::new` of it, either boxed there with the allocation in the row. A borrow in the closure's signature takes a borrow from anywhere, as Rust's elided `dyn Fn(&[T]) -> T` is `for<'a>`: `&[T]` there is a region binder of the type, so one field is handed a slice of a local array, of a `Buf` on the heap and of a `Buf` in an arena, and a method that builds the slice from a `Buf` in any region says so with a region parameter, `fn all<r>(&self, b: &Buf<T> in r)`. The closure may not keep what it is handed past the call, nor return a borrow of it (``error[R-Dyn]``, whose message says to return a copy or an index). Call the field through parentheses, `(s.f)(xs)`, as Rust does; `destroy s` frees the box with the struct.

A boxed closure holds no borrow, as Rust's `'static` `Box<dyn Fn>` field: a closure capturing a reference (`|x| x +% *p` with `p: &Int`) into a `Box<dyn Fn(…)>` is ``error[R-Dyn]``, whose message names the fix. So a struct of boxed closures can be handed `&mut` beside a borrow of a local (`r.add(&deps[..], f)`, `deps` declared in the caller). Capture what the reference points to by value (`let v = *p; |x| x +% v`); where the closure must keep a reference, mark the type `Box<dyn Fn(…) + &>` (Rust's `+ '_`), and then the struct may hold a borrow: a call handed `&mut` of it and a borrow of a local is ``error[R-Store]: `add1` may store a borrow of `deps` through parameter `r` ``, whose message names the field. Declare what is borrowed where it outlives the struct (a parameter of the caller), or keep the marked boxes in a struct of their own that such calls are not handed; the R-Loan of a later call handed both says the same.

```weir
use std::buf::{Buf};

struct Scorer<T> {
    name: Str,
    f: Box<dyn Fn(&[T]) -> T>,
}

impl<T: copy> Scorer<T> {
    fn upto<r>(&self, b: &Buf<T> in r, n: usize) -> T {
        if n <= b.len() { (self.f)(&b[..n]) } else { (self.f)(&b[..]) }
    }

    fn all<r>(&self, b: &Buf<T> in r) -> T {
        (self.f)(&b[..])
    }
}

fn main() -> Int with Alloc {
    let bonus = 10;
    let s: Scorer<Int> = Scorer {
        name: "sum",
        f: Box::new(|xs: &[Int]| {
            let t = 0;
            for x in xs { t +%= *x }
            t +% bonus
        }),
    };
    let a: [Int; 3] = [1, 2, 3];
    let n = (s.f)(&a[..]);
    let b: Buf<Int> = Buf::new();
    b.push(4);
    b.push(5);
    let m = s.upto(&b, 1) +% s.all(&b);
    let ar = arena();
    let k = with ar {
        let c: Buf<Int> = Buf::new();
        c.push(30);
        s.all(&c)
    };
    event(s.name);
    destroy s;
    n +% m +% k
}

//> outcome: value 89
//> trace: sum
```

## 17. A container's conversions are trait impls, as in Rust

Write `From` and `FromIterator` for a container the way Rust does: declare the trait (std has neither) and implement it. A receiver-less trait method is called on the type, a generic one too, its type arguments inferred (`Buf::from(s)`, decision 9250). A trait method with type parameters of its own, Rust's `from_iter<I: Iterator<Item = T>>`, is a function of each implementing type, not an operation of the trait (decision 9252): call it on the type, `Stack::from_iter(it)`, since `C::from_iter(it)` through a bound `C: FromIterator<T>` is `error[S-Type]`, whose message says so. A container that stores the `T`s it is handed says `T: owned`. `impl<T: Eq> Eq for Set<T>` may compare a `Buf<T>` field with `==` (decision 9251).

```weir
use std::buf::{Buf};
use std::iter::{Iterator};

trait From<S> {
    fn from(s: S) -> Self with Alloc;
}

trait FromIterator<T> {
    fn from_iter<I: Iterator<Item = T>>(iter: I) -> Self with Alloc, I::E;
}

struct Stack<T> {
    xs: Buf<T>,
}

impl<T: owned> FromIterator<T> for Stack<T> {
    fn from_iter<I: Iterator<Item = T>>(iter: I) -> Stack<T> with Alloc, I::E {
        let xs: Buf<T> = Buf::new();
        for x in iter { xs.push(x) }
        Stack { xs }
    }
}

impl<T> From<Stack<T>> for Buf<T> {
    fn from(s: Stack<T>) -> Buf<T> with Alloc {
        let Stack { xs } = s;
        xs
    }
}

fn main() -> usize with Alloc {
    let a: [Int; 3] = [1, 2, 3];
    let s = Stack::from_iter(a.iter().copied());
    let b: Buf<Int> = Buf::from(s);
    b.len()
}

//> outcome: value 3
//> trace:
```

A conversion that drops elements says so on its `impl`: under `impl<T: owned + drops {Alloc}>`, a method `with Alloc` may drop a `T` (`From`'s `let _ = xs.pop()`), as an inherent method may (§19). An iterator parameter that owns memory (`v.into_iter()`) is dropped by `from_iter` once the loop ends: bound it `I: drops {Alloc}` and write `Alloc` after `I::E` in the impl's row (`with I::E, Alloc`), since destroying `I` takes the innermost capability of each effect its glue needs, and `I::E` at a `Buf`'s iterator is a `Free` the bound does not name (``error[R-DropRow]`` otherwise, R-DropRow clause 14). A function shaped like `std::sim::world`, which drops a result of its callback's type before returning another, bounds that type `T: drops {Alloc}` with `Alloc` in its row; `world`, `net_world` and `disk_world` do, so their bodies may return a `Buf`.

```weir
use std::buf::{Buf};
use std::iter::{Iterator};
use std::string::{String};

trait FromIterator<T> {
    fn from_iter<I: Iterator<Item = T>>(iter: I) -> Self with Alloc, I::E;
}

struct Stack<T> {
    xs: Buf<T>,
}

impl<T: owned + drops {Alloc}> FromIterator<T> for Stack<T> {
    fn from_iter<I: Iterator<Item = T> + drops {Alloc}>(iter: I) -> Stack<T> with I::E, Alloc {
        let xs: Buf<T> = Buf::new();
        for x in iter { xs.push(x) }
        Stack { xs }
    }
}

fn retry<T: drops {Alloc}>(make: fn() -> T, n: Int) -> T with Alloc {
    let out = make();
    for _ in 1..n {
        out = make();
    }
    out
}

fn main() -> usize with Alloc {
    let v: Buf<String> = Buf::new();
    v.push(String::from_str("a"));
    v.push(String::from_str("b"));
    let s = Stack::from_iter(v.into_iter());
    let b = retry(
        || {
            let b: Buf<Int> = Buf::new();
            b.push(1);
            b
        },
        3,
    );
    s.xs.len() +% b.len()
}

//> outcome: value 3
//> trace:
```

## 18. A value leaves its box with `Box::into_inner`

`*b` reads through a box and copies, so a payload that is not `copy` cannot move out by it (`error[W-Move]`). `Box::into_inner(b)` takes the owned box, frees its block and answers the payload, whose destructor does not run there: no `clone()` of the payload, and no placeholder value written in with `replace` (docs/research/unbox.md). Its `Free` comes from the row, as dropping `b` would take it. A list taken apart node by node:

```weir
struct Node {
    v: Int,
    next: Option<Box<Node>>,
}

fn sum(l: Option<Box<Node>>) -> Int with Free {
    let acc = 0;
    let cur = l;
    while let Some(b) = cur {
        let Node { v, next } = Box::into_inner(b);
        acc = acc +% v;
        cur = next;
    }
    acc
}

fn main() -> Int with Alloc {
    let l = Some(Box::new(Node { v: 1, next: Some(Box::new(Node { v: 2, next: None })) }));
    sum(l)
}

//> outcome: value 3
//> trace:
```

## 19. One `impl` block for a container, its `drops` bound on the block

A container over `T` writes its methods in one `impl<T: drops {Alloc}>` block: each method keeps the bound only where its row names `Alloc` (surface.md §10, decision 10066), so `push` and `new`, which allocate, are bounded and `len`, `get` and `pop`, which destroy no `T`, are not, and a caller of `len` needs no `Alloc`. A method that destroys a `T` (dropping a popped element, assigning over a slot) writes `with Alloc`; without it each call with a `T` that owns memory is ``error[R-TypeBound]``, whose message names the method and the edit. Two blocks, `impl<T>` for the methods without `Alloc` and the bounded one, are the same program and still valid.
A method needing a bound the block does not give (`T: Eq` for one method) goes in an `impl` block of its own: an inherent method cannot add a `where` bound on its impl's parameter (``S-Name: `T` is a parameter of the enclosing `impl` ``). And `x.clone()` of a `T` cannot be served by a region-generic `Alloc in r`, so a method that would clone a key for its caller takes a closure that makes it instead (`HashMap::get_or_insert_from(&k, |k| (key, v))`). A cursor holds a borrow of the container or of its entries, and its `next` copies that borrow into a local before it reads through it (`let map = self.map; let e = map.entries.get(self.at)?; … Some((&e.k, &e.v))`): the item then borrows the container, where one read through `self.map.entries` borrows the cursor, which `next` may not lend from (R-HandOut).

```weir
use std::buf::{Buf};
use std::string::{String};

struct Stack<T> {
    xs: Buf<T>,
}

impl<T: drops {Alloc}> Stack<T> {
    fn new() -> Stack<T> with Alloc {
        Stack { xs: Buf::new() }
    }

    fn push(&mut self, x: T) with Alloc {
        self.xs.push(x)
    }

    fn drop_top(&mut self) with Alloc {
        let _ = self.xs.pop();
    }

    fn len(&self) -> usize {
        self.xs.len()
    }
}

fn main() -> usize with Alloc {
    let s: Stack<String> = Stack::new();
    s.push(String::from_str("a"));
    s.push(String::from_str("b"));
    s.drop_top();
    s.len()
}

//> outcome: value 1
//> trace:
```

A container that moves `T` values between its own places, as a linked list's nodes do (`self.head = Some(Box::new(Node { val: v, next: old }))`), writes `impl<T: owned + drops {Alloc}>`: without `owned` a `T` may hold a borrow, and the move is refused, often at many lines at once (R-Loan, R-Store, R-Escape, R-ShapeStable). Each of those reports says what it refused, then that a value of `T` counts as holding a borrow unless its bound says `owned`, and suggests the bound at `T`'s declaration; where one bound causes several, each says how many. The Stack above needs none, since its `Buf` does the moving.

An `Iterator` whose items borrow the container says so in its item type, `type Item = &T;`, and holds the container as a `&` field and its position as a `usize`; `next` copies that field into a local and borrows through it:

```weir
use std::buf::{Buf};
use std::iter::{Iterator};
use std::string::{String};

struct Iter<T>: forget {
    xs: &Buf<T>,
    at: usize,
}

impl<T> Iterator for Iter<T> {
    type Item = &T;

    fn next(&mut self) -> Option<&T> {
        let xs = self.xs;
        let i = self.at;
        if i < xs.len() {
            self.at = i +% 1;
            Some(&xs[i])
        } else {
            None
        }
    }
}

fn main() -> usize with Alloc {
    let v: Buf<String> = Buf::new();
    v.push(String::from_str("ab"));
    v.push(String::from_str("c"));
    let t: usize = 0;
    let it = Iter { xs: &v, at: 0 };
    for x in it { t +%= x.byte_len() };
    t
}

//> outcome: value 3
//> trace:
```

## 20. Text goes to its sink: a `BufferedWriter` for files, `f"…"` for literals

Each `Writer::write_all` is a write of the file, a system call natively, so writing a file a line or a number at a time costs a call each: a ray tracer writing 786,432 pixels as text made 786,433 `pwrite`s. `w.buffered()` makes the `Writer` a `std::fs::BufferedWriter`, which holds what it is given and writes 8 KiB at a time, with no allocation: the same file took 713, and the run 0.78 s where it had taken 1.24 s. `close` writes the rest and answers its error, and an abort past it drops what it held. Keep the `Writer` for positional writes (`write_at`, `read_at`, `size`), which a `BufferedWriter` does not have, and for data already whole in one buffer, which `write_all` writes in one call either way.

A literal is its text as a borrowed `Display` value: `f"…"`'s holes are evaluated where it is written and its text is formatted straight into the sink, `out.write_fmt(f"…")`, `s.push_fmt(f"…")`, `println(f"…")`, with no `String` and no `Alloc` (reference.md §1.6). Bound once, `let line = f"…";`, it goes to several sinks with its holes evaluated once. `String::from_fmt(f"…")` builds the `String`, for text that is kept: returned, stored, or traced by `event`.

A hole formats itself as Rust's `format_spec` asks, `{n:04}`, `{b:02x}`, `{x:.3}`, `{v:?}`, `{name:<12}`, still straight into the sink (reference.md §1.6): a padded, hexadecimal or fixed-point piece needs no helper and no `String` of its own. A width, a precision or a radix computed at run time is a `std::string::Spec`, which goes into the same holes: `let right = Spec { width };`, then `f"{right.int(&n)} {right.float(&x)}"` (examples/wc.weir), and for a loop that pushes spaces up to a column, `Spec { width }.text(&name)`.

```weir
use std::fs::{Fs, Dir};
use std::error::{ErrorKind};
use std::memfs::{MemFs, root};

// A line per number, formatted into the file's buffer: no `String`, no `Alloc`.
fn save(dir: &Dir, n: usize) -> Result<Unit, ErrorKind> with Fs {
    let out = dir.create(b"squares.txt")?.buffered();
    for i in 0..n {
        out.write_fmt(f"{i *% i}\n")?;
    }
    out.close()
}

fn main() -> usize with Alloc, Loopback, Panic {
    with MemFs(slots());
    let dir = root().expect("a root");
    save(&dir, 100).expect("saved");
    dir.read_all(b"squares.txt").expect("read back").len()
}

//> outcome: value 454
//> trace:
```

## 21. A command line is a struct, logging is `Log` in the row

A program declares the struct it wants its command line to be, and one line for each field: `let c: Config = from_env("pack", "pack files");` is then all of the parsing in `main` (`std::cli`). The field's type says how the option behaves: `Bool` is a switch, a `flag`, a number or a `Buf<u8>` takes a value, an `opt`, `Option<T>` may be absent, `Buf<T>` may be repeated, and an enum of names is read by `DeriveChoice`. What is not a `Bool`, an `Option` or a `Buf` of values must be given, unless its line has a default, `.or("1")`. The line holds the name (the field's), what the value is called and the help, `opt("jobs", "N", "pack N files at once")`, and `.short('j')` where there is a short name; a line made by `arg` is a positional argument, and a `Buf` there takes the rest. `--help`, the usage line and the errors come from the same two, and a line that names no field, or a field without a line, is an error at the first run. A type of the program's own is `impl FromArg` with one line, `value_with(|b| …)`; subcommands are an enum of such structs (`DeriveCommands`); what only the program can judge ends in `misuse(&c, "pack", "--out needs a file")`. A test reads a line with `parse("pack", "pack files", &["-j4", "a"])`, whose `Err` holds the text a user would see and the status.

The layer below is `std::args::Parser`, a loop over the arguments: `while let Some(arg) = p.next()? { … }`, `arg.is('j', "jobs")`, `p.value_usize()?`, `other.unexpected()`. It is for a command line a struct cannot say, one where an option undoes an earlier one (wgrep/config.weir, whose `-p -N` is not `-N -p`). A single positional number is one line, `parse_arg_or(0, parse_int, 4)`, which answers the default for a wrong argument as for a missing one: right for a benchmark, wrong for a program a user runs.

Code that reports what it does has `Log` in its row and calls `info`, `warn` or `debug` with an `f"…"`, which is formatted only when the handler enables the level; `main` picks the handler from the flags, as §7 says. What a program will read from the log is a field beside the message and not a part of its text: `info_with("packing", &[field("jobs", c.jobs)])`, with `text(name, bytes)` for text. A handler of your own is two clauses: `JsonLines` below writes each record as a line of JSON, where a number stays a number.

```weir
use std::cli::{Args, DeriveArgs, DeriveChoice, FromArg, Given, Opt, Options, arg, flag, opt, parse, value_with};
use std::buf::{Buf};
use std::log::{Field, Level, Log, Value, debug_with, field, info_with, text, warn};
use std::string::{Display, Fmt, print, println, put_str, put_utf8_lossy};

enum Order {
    AsGiven,
    LargestFirst,
}

impl FromArg for Order = DeriveChoice;

// The level of `--log`: a type of the program's own around `std::log`'s.
struct Loud(Level): copy;

impl FromArg for Loud {
    fn from_arg() -> Loud with Given, Alloc {
        value_with(|b| Level::parse(b).map(Loud).ok_or("not a level"))
    }
}

struct Config {
    jobs: usize,
    log: Loud,
    order: Order,
    out: Option<Buf<u8>>,
    dry_run: Bool,
    files: Buf<Buf<u8>>,
}

impl Args for Config = DeriveArgs;

impl Options for Config {
    fn options() -> &[Opt] {
        const OPTS: [Opt; 6] = [
            opt("jobs", "N", "pack N files at once").short('j').or("1"),
            opt("log", "LEVEL", "say what is done, from LEVEL up").short('l').or("info"),
            opt("order", "HOW", "which files go first").or("as-given"),
            opt("out", "FILE", "write to FILE").short('o'),
            flag("dry-run", "write nothing").short('n'),
            arg("files", "FILE", "what to pack"),
        ];
        &OPTS
    }
}

fn work(c: &Config) with Log {
    info_with("packing", &[field("files", c.files.len()), field("jobs", c.jobs)]);
    for f in &c.files {
        if f.is_empty() { warn("an empty name") } else { debug_with("reading", &[text("file", f)]) }
    }
}

// Bytes as a JSON string: `"` and `\` escaped, a control byte as a space.
struct Json {
    b: &[u8],
}

impl Display for Json {
    fn fmt(&self) with Fmt {
        put_str("\"");
        let run = 0usize;
        for i in 0..self.b.len() {
            let x = self.b[i];
            if x != b'"' && x != b'\\' && 0x20 <= x { continue };
            if run < i { put_utf8_lossy(&self.b[run..i]) };
            put_str(if x == b'"' { "\\\"" } else if x == b'\\' { "\\\\" } else { " " });
            run = i +% 1;
        }
        if run < self.b.len() { put_utf8_lossy(&self.b[run..]) };
        put_str("\"")
    }
}

// A field as a member of a JSON object: a number stays one, but for what JSON cannot say.
struct Member {
    f: Field,
}

impl Display for Member {
    fn fmt(&self) with Fmt {
        f",\"{self.f.name}\":".fmt();
        match self.f.value {
            Text(b) => Json { b }.fmt(),
            Float(x) if !x.is_finite() => "null".fmt(),
            v => v.fmt(),
        }
    }
}

// A handler of the program's own: each record as a line of JSON on standard output.
handler JsonLines(max: Level) for Log with Stdout {
    fn enabled(level, _) {
        level <= self.max
    }
    fn record(level, target, message, fields) {
        let m = Json { b: message };
        print(f"{{\"level\":\"{level}\",\"target\":\"{target}\",\"msg\":{m}");
        for f in fields { print(f"{Member { f: *f }}") };
        println("}")
    }
}

fn run(line: &[Str]) with Alloc, Stdout {
    match parse::<Config>("pack", "pack files", line) {
        Ok(c) => with JsonLines(c.log.0) { work(&c) },
        Err(stop) => print(&stop.text),
    }
}

// Command lines written here, to be read below: a program's `main` begins
// `let c: Config = from_env("pack", "pack files");`.
fn main() with Alloc, Stdout {
    run(&["-j4", "--log=debug", "a.txt", "", "b \"2\".txt"]);
    run(&["--log", "loud"]);
    run(&["--help"])
}
//> {"level":"INFO","target":"","msg":"packing","files":3,"jobs":4}
//> {"level":"DEBUG","target":"","msg":"reading","file":"a.txt"}
//> {"level":"WARN","target":"","msg":"an empty name"}
//> {"level":"DEBUG","target":"","msg":"reading","file":"b \"2\".txt"}
//> pack: invalid value "loud" for --log: not a level
//> usage: pack [options] [FILE]...
//> `pack --help` says more
//> pack: pack files
//>
//> usage: pack [options] [FILE]...
//>
//> arguments:
//>   [FILE]...        what to pack
//>
//> options:
//>   -j, --jobs N     pack N files at once (default 1)
//>   -l, --log LEVEL  say what is done, from LEVEL up (default info)
//>       --order HOW  which files go first: as-given|largest-first (default as-given)
//>   -o, --out FILE   write to FILE
//>   -n, --dry-run    write nothing
//>   -h, --help       print this
//> outcome: value ()
//> trace:
```

## 22. An error type shows itself through `Display`

An error enum a program prints implements `std::string::Display`: its `fn fmt(&self) with Fmt` matches on `*self` and formats each variant with `f"…".fmt()`, the text going straight into whatever sink the caller formats into (§20), or `"…".fmt()` for a text with no hole. Each place that prints the error then writes `f"{e}"`, and no `String` is built to describe it; `impl Debug for E = DeriveDebug;` stays for tests (§6).

```weir
use std::string::{Display, Fmt, println};

// Why a line could not be read; columns count from 0.
enum BadLine: copy {
    // A byte that is no digit, at its column.
    NotDigit(usize, u8),
    // A line with nothing on it.
    Empty,
}

impl Display for BadLine {
    fn fmt(&self) with Fmt {
        match *self {
            NotDigit(x, c) => f"column {x}: '{char::from(c)}' is no digit".fmt(),
            Empty => "the line is empty".fmt(),
        }
    }
}

// The line's decimal digits as a number.
fn number(b: &[u8]) -> Result<u64, BadLine> {
    if b.len() == 0 { return Err(Empty) };
    let n: u64 = 0;
    for &c in b, x in 0.. {
        if !(c in b'0'..=b'9') { return Err(NotDigit(x, c)) };
        n = n *% 10 +% u64::from(c -% b'0');
    }
    Ok(n)
}

// Prints the number on `line`, or why there is none.
fn show(line: &[u8]) with Stdout {
    match number(line) {
        Ok(n) => println(f"{n}"),
        Err(e) => println(f"bad line: {e}"),
    }
}

fn main() with Stdout {
    show(b"42");
    show(b"4x");
    show(b"");
}

//> 42
//> bad line: column 1: 'x' is no digit
//> bad line: the line is empty
//> outcome: value ()
//> trace:
```

## 23. A callback is a type parameter `P: Fn(A) -> R`

A function that takes a function to call takes it as a type parameter, `P: Fn(&[u8]) -> Result<T, E>`, calls it as `parse(b)` and names `P::E` in its row: `P::E` is what the callback performs, and each caller supplies it (reference.md §3.8). The call is the bound's method, `parse.call(b)`, as Rust's `f(x)` is `Fn::call`'s, and its arguments are typed from the bound as a function's are. A parameter of type `fn(&[u8]) -> T with Alloc, Panic {panic: terminal}` puts the row in the type instead: every callback passed must fit that one row, and every function that passes a callback on repeats it in its own signature. Below, `solve`'s row names no `Panic`, though `first_plus_len` indexes with it: `main`, which passes it, supplies it.

Write `P::E` before the `Alloc` a `T` is destroyed with, `with P::E, F::E, Alloc, Stdout`, as §17 writes `with I::E, Alloc`: destroying a `T` takes the innermost `Alloc` in scope, so with the callbacks' rows last, a callback that allocates (`bytes` below, `P::E` = {Alloc}) makes the destruction of `t` R-DropRow at the call.

```weir
use std::buf::{Buf};
use std::string::{Display, println};

// Parses `input` once, runs `part1` on what `parse` made and prints its answer, or why the
// input could not be parsed.
fn solve<T: drops {Alloc}, E: Display, A: Display, P: Fn(&[u8]) -> Result<T, E>, F: Fn(&T) -> A>(
    input: &[u8],
    parse: P,
    part1: F,
) with P::E, F::E, Alloc, Stdout {
    match parse(input) {
        Ok(t) => println(f"part 1: {part1(&t)}"),
        Err(e) => println(f"bad input: {e}"),
    }
}

// The input's bytes, in a buffer of their own.
fn bytes(b: &[u8]) -> Result<Buf<u8>, Str> with Alloc {
    if b.len() == 0 { return Err("the input is empty") };
    let v: Buf<u8> = Buf::new();
    v.extend_from_slice(b);
    Ok(v)
}

// The first byte plus how many there are.
fn first_plus_len(v: &Buf<u8>) -> usize with Panic {
    usize::from(v[0]) + v.len()
}

fn main() with Alloc, Panic, Stdout {
    solve(b"ab", bytes, first_plus_len);
    solve(b"", bytes, first_plus_len);
    solve(b"abc", |b| -> Result<usize, Str> { Ok(b.len()) }, |n| *n * 2);
}

//> part 1: 99
//> bad input: the input is empty
//> part 1: 6
//> outcome: value ()
//> trace:
```

A generic function may pass its callbacks on unchanged, `solve(input, parse, part1)`. What does not check yet: a function that adapts a callback by wrapping it in a closure of its own, `|b| { let r: Result<T, BadInput> = Ok(parse(b)); r }` to hand a parser that cannot fail where a fallible one is taken, is refused (R-Store at the call, R-Canon at `parse(b)`), so give such a caller a parser that answers the `Result` itself.

**When the callback waits.** Nothing may wait under `F: Fn`: no file or socket, no `sleep`, no channel, in a callback of your own or of an iterator's `map` and `filter`. The refusal is R-Canon, which advises a `for` loop, or R-Bound, which asks for `Fs any`, with an R-Loan of "an S edge" beside it. Where no loop can stand, since the callback is an argument, the parameter is `f: fn(A) -> R`. What the closure performs then stays with the function that writes it: neither `joined` nor `framed` below has `Fs` in its row.

| | `F: Fn(A) -> R` | `f: fn(A) -> R` |
|---|---|---|
| may wait | no | yes |
| may be kept in a struct, answered | yes | no, it lasts for the call |
| may write what it captures | yes | yes |
| the row of the function that calls it | `F::E` | nothing; `f: fn(A) with Write` for an effect the function supplies |

A function that waits itself between two calls of `f`, as one that tries again after a `sleep` does, says `with Clock local` (or `Fs local`): it goes on in the thread it started in, so `f` need not be `portable`, which R-Migrate asks otherwise.

A callback handed on is written `|name| read(name)`. The bare `read` does as well in many places, but is R-Envelope-Decl in a `pub fn` where something alive owns memory, and that message does not say this.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::memfs::{MemFs, root};
use std::string::{println};

// `read` may wait: it is a `fn` parameter, and its caller's `Fs` does not show here.
pub fn joined(
    names: &[&[u8]],
    read: fn(&[u8]) -> Result<Buf<u8>, ErrorKind>,
) -> Result<Buf<u8>, ErrorKind> with Alloc {
    let all: Buf<u8> = Buf::new();
    for name in names { all.extend_from_slice(&read(*name)?) };
    Ok(all)
}

// Hands `read` on. `all` owns memory, so not `joined(part, read)` but a closure that calls it.
pub fn framed(
    names: &[&[u8]],
    read: fn(&[u8]) -> Result<Buf<u8>, ErrorKind>,
) -> Result<Buf<u8>, ErrorKind> with Alloc {
    let all = Buf::from_slice(b"<");
    all.extend_from_slice(&joined(names, |name| read(name))?);
    all.push(b'>');
    Ok(all)
}

fn page(dir: &Dir) -> Result<Buf<u8>, ErrorKind> with Alloc, Fs local {
    framed(&[b"head", b"body"], |name| dir.read_all(name))
}

fn main() with Alloc, Loopback, Panic, Stdout {
    with MemFs(slots());
    let dir = root().expect("a root");
    dir.write_all(b"head", b"a").expect("head written");
    dir.write_all(b"body", b"bc").expect("body written");
    println(f"{page(&dir).expect("a page")}");
    println(f"{framed(&[b"x"], |name| Ok(Buf::from_slice(name))):?}")
}
//> <abc>
//> Ok(b"<x>")
//> outcome: value ()
//> trace:
```

## 24. A callback that can fail answers a `Result`

A callback that can fail answers `Result<T, E>`, and the function that calls it reads the answer with `match` or passes it on with `?`. A `Throw<E>` in the callback's row does not reach that function: under `P: Fn`, the throw is part of `P::E`, which the function's caller supplies, so a `catch(|| parse(b))` the function writes around the call never sees it, and the error lands in the caller's handler instead (a `catch` in `main` around the call of `solve`). With a `fn(&[u8]) -> T with Throw<E>` parameter the function can catch it, but every caller's row repeats the `Throw<E>` (§23), and `catch(|| parse(b))` with a borrowed argument is refused today (R-Loan), leaving a `handler` of the function's own. The `Result` says in the type what can go wrong.

A closure passed as the callback uses `?` as a function does: the bound fixes its result as the `Result`, and `?` returns the `Err` from the closure (`doubled` below; reference.md §3.8). A fold that can fail is the same loop as `total`'s, `?` in its body: std's `try_fold` takes a step that writes its accumulator in place and answers `Ok(())`, which is no shorter than the loop.

```weir
use std::string::{println};

// The sum of what `parse` reads from each of `words`, or the first word's error.
fn total<P: Fn(Str) -> Result<u64, Str>>(words: &[Str], parse: P) -> Result<u64, Str> with P::E {
    let t: u64 = 0;
    for w in words { t = t +% parse(*w)? };
    Ok(t)
}

// A word's decimal digits as a number.
fn number(s: Str) -> Result<u64, Str> {
    let b = s.as_bytes();
    if b.len() == 0 { return Err("an empty word") };
    let n: u64 = 0;
    for i in 0..b.len() {
        let c = b[i];
        if !(c in b'0'..=b'9') { return Err("a byte that is no digit") };
        n = n *% 10 +% u64::from(c -% b'0');
    }
    Ok(n)
}

// Prints the total of `words`, or why there is none.
fn show(words: &[Str]) with Stdout {
    match total(words, number) {
        Ok(t) => println(f"total {t}"),
        Err(e) => println(f"bad input: {e}"),
    }
}

// Prints twice the total of `words`, its callback a closure whose `?` returns from it.
fn doubled(words: &[Str]) with Stdout {
    match total(words, |w| Ok(number(w)? *% 2)) {
        Ok(t) => println(f"doubled {t}"),
        Err(e) => println(f"bad input: {e}"),
    }
}

fn main() with Stdout {
    show(&["12", "30"]);
    show(&["12", "3x"]);
    doubled(&["4", "5"]);
    doubled(&["4", ""]);
}

//> total 42
//> bad input: a byte that is no digit
//> doubled 18
//> bad input: an empty word
//> outcome: value ()
//> trace:
```

Many such answers, one per item, are collected with `it.try_collect()`, a `Result<Buf<T>, E>`: the items in order, or the first `Err`, after which nothing more is pulled and what was collected is destroyed. `words.map(|w| number(w)).try_collect()?` is Rust's `collect::<Result<Vec<_>, _>>()?`; `try_collect` is `std::iter`'s function, a method of every `Iterator` that declares none of the name.

## 25. Native speed is measured natively, by Weir line

The interpreter's speed says nothing of native code's: measure a build of `weir build -O`. `-g` adds DWARF line tables in Weir lines, so after `perf record`, `perf annotate` shows each instruction under the Weir line it came from, where a build without `-g` gives `perf report` only the function (`w.fn_paths.1`, as native code names a Weir function). `weir build -O --remarks` names, beside it, each loop the vectorizer met at its Weir line (`sum.weir:4:5: remark: vectorized loop (vectorization width: 4, interleaved count: 2)`, or `loop not vectorized: Cannot vectorize early exit loop` for a search), and `perf stat -e instructions:u` compares two forms of one loop (§1). For a recursive count of lattice paths:

```sh
weir build -O -g paths.weir -o paths
perf record ./paths
perf annotate --stdio w.fn_paths.1
```

```text
         : 7    fn paths(x: u64, y: u64) -> u64 with Panic {
         : 8    if x == 0 || y == 0 {
    2.92 :   2470:   push   %r15
    …
   11.89 :   2486:   test   %dl,%cl
    0.00 :   2488:   je     24b2 <w.fn_paths.1+0x42>
         : 19   return 1
         : 20   };
         : 21   let right = paths(x - 1, y);
    5.55 :   248a:   lea    -0x1(%rdi),%rax
    …
    5.46 :   2497:   call   2470 <w.fn_paths.1>
    1.82 :   249c:   mov    %rax,%r15
         : 28   let up = paths(x, y - 1);
    …
    5.13 :   24a8:   call   2470 <w.fn_paths.1>
         : 33   right + up
    3.64 :   24ad:   add    %r15,%rax
    0.00 :   24b0:   jb     24b8 <w.fn_paths.1+0x48>
```

The `jb` under `right + up` is the overflow check `Panic` asks for, its panic path out of line. `weir test --native` builds at `-O0`: time a hot path in a `weir build -O` binary, not in a native test (§6).

An `enum` that is `copy` is copied whole by `let op = code[pc]; match op { … }`: its tag and every operand are taken apart before the jump. `match &code[pc] { Add { to, .. } => … *to … }` loads in each arm the operands that arm uses. In a machine of five instructions the borrow took a third fewer instructions, 10.0 against 14.8 thousand million, and yet a sixth more cycles. So write the copy, which reads better, and try the borrow where a profile shows the `match`, by cycles. In a `match` on a pair of values a last arm `(x, y) => slow(x, y)` rebuilds both; `_ => slow(regs[a], regs[b])` does not (8% of the instructions of such an addition, no difference in cycles).

Three shapes cost a vector kernel at `-O` whatever its source says: an `i1` vector (a compare's result) live across blocks or joined by a shuffle is taken apart a lane at a time at the x86-64 baseline (thousands of `movzbl`/`pinsrb`), so keep lane values and compare once; a call anywhere in a hot loop's hit path can make LLVM spill and reload the loop's vectors every iteration, even when the path never runs, so move the hit's work out of the loop; and two 32-lane `to_bits` joined into a `u64` (`lo | hi << 32`) can become a `<64 x i1>`, which x86 without AVX-512 builds a lane at a time, so test each half. Where instructions, not cycles, are the question, `valgrind --tool=callgrind --dump-instr=yes --dump-line=yes` of a build with `-g` at two round counts gives, by their difference, each Weir line's instructions per round.

A scalar loop over an enum in a buffer, an interpreter's above all, pays for each copy of it the source asks for. Three habits, each measured on a register machine whose values are `enum Value { Nil, Whole(i64), Float(f64) }`:

- *Store in the arms.* `match (xs[a], xs[b]) { (Whole(x), Whole(y)) => xs[to] = Whole(x +% y), … }` and not `xs[to] = match … { … => Whole(x +% y), … }`: the value of the second is made in the frame, its tag and its payload two stores, and read back by one load of both, which waits for them. 900 million operations took 13.5G cycles the first way and 19.8G the second, at almost the same instruction count.
- *Match the places.* `match (xs[a], xs[b])` with `_ => slow(xs[a], xs[b])` as its last arm, and not `let x = xs[a]` before it or a binder of the whole in it, `(x, y) => slow(x, y)`, which is put together again variant by variant: 2,499M to 2,207M instructions for a recursive `fib`.
- *Borrow the operation.* `match &code[pc]`, and not `let op = code[pc]; match op`: the copy takes every operand apart, needed or not, before it jumps. 11% fewer instructions and 15% fewer cycles over four variants, 14% and 22% over twelve.

## 26. Compile-time checks are `const _`; a fieldless variant from its binder

A puzzle's examples, or any fact the program should never compile without, are a function that panics when one fails and a `const _` that calls it (reference.md §5.10). Every `const` is evaluated while the program compiles, so `weir check`, `weir run`, `weir test` and `weir build` each stop at a wrong example, and nothing can name a `const _`: it draws no `S-UnusedItem`, nor do the functions only it calls, and a module may hold several. A `const` with a name nothing reads is evaluated just the same, but warned of.

```weir
fn score(line: &[u8]) -> Int {
    let s = 0;
    for i in 0..line.len() { if line[i] == b'#' { s = s +% 1 } };
    s
}

// The puzzle's examples, checked while the program compiles.
fn examples() -> Unit with Panic {
    if score(b"#.#") != 2 { Panic.panic("score of `#.#` is not 2") }
    if score(b"...") != 0 { Panic.panic("score of `...` is not 0") }
}

const _: Unit = examples();

fn main() -> Int {
    score(b"##.#")
}

//> outcome: value 3
//> trace:
```

A wrong example stops the program before it runs:

```weir
fn score(line: &[u8]) -> Int {
    let s = 0;
    for i in 0..line.len() { if line[i] == b'#' { s = s +% 1 } };
    s
}

fn examples() -> Unit with Panic {
    if score(b"#.#") != 3 { Panic.panic("score of `#.#` is not 3") }
}

const _: Unit = examples();

fn main() -> Int {
    score(b"##.#")
}

//> error[R-Comptime]: evaluating `_` halts: "score of `#.#` is not 3"
//>   --> main.weir:11:1
//>    |
//> 11 | const _: Unit = examples();
//>    | ^^^^^^^^^^^^^^^^^^^^^^^^^^^
//> note: the panic site
//>   --> main.weir:8:29
//>    |
//>  8 |     if score(b"#.#") != 3 { Panic.panic("score of `#.#` is not 3") }
//>    |                             ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
```

The check runs at compile time, so what it calls runs there too: within the package any function whose row the compile-time root supplies (`Alloc`, `Free`, `Panic`), and of another package, std's included, only one that package declares `pub const fn`. Calling another is `error[R-Comptime]` at the call, `` `Type::method` of package `std` runs at compile time here, but its interface does not mark it `const fn` ``: write the step out (a `match` for an `Option`), or check it from a test instead.

Reflection builds a variant from its `comptime for` binder with a reflected literal: `[v] {}` is the variant `v` itself where no variant of the type has a payload field, and `[v] { [f]: e }` builds one that has fields, `e` evaluated once per field (reference.md §5.11). The type is a concrete one: a `reflect` bound promises nothing of payloads, so a generic function writes the second form.

```weir
enum Colour: copy {
    R,
    O,
    Y,
    G,
    B,
    V,
}

impl Colour {
    fn by_initial(c: u8) -> Option<Colour> {
        comptime for v in variants::<Colour>() {
            if v.name.as_bytes()[0] | 0x20 == c { return Some([v] {}) }
        };
        None
    }

    fn by_name(name: &[u8]) -> Option<Colour> {
        comptime for v in variants::<Colour>() {
            if v.name.as_bytes() == name { return Some([v] {}) }
        };
        None
    }
}

fn main() -> Int {
    match (Colour::by_initial(b'g'), Colour::by_name(b"V")) {
        (Some(Colour::G), Some(Colour::V)) => 1,
        _ => 0,
    }
}

//> outcome: value 1
//> trace:
```

A reflected name is never empty, so `v.name.as_bytes()[0]` needs no test, written in place as here or through a `let` (reference.md §5.11).

The other way, a variant's index, is `std::cmp`'s derive: `impl Ordinal for Colour = DeriveOrdinal;` gives `c.ordinal()`, Rust's `c as usize`, a load of the tag under `-O` for at most 256 variants, and usable in a `const`. It serves an enum with payloads too, ignoring the payload; no fact bounds it by the variant count, so `table[c.ordinal()]` needs `Panic` or a test. Where a table has an entry a variant and its reader no `Panic`, the index is a method whose `match` answers the literals, `fn index(self) -> usize ensures result < COLOURS`, and `TABLE[c.index()]` is proved.

## 27. A fork-join is a scope over the executor in scope

Tasks that write their results in place, and are all done before the code after them reads those, are a scope: `with Scope(open()) { … }` around the `fork`s, under the caller's executor, never a `Pool` installed for the occasion (§7) and never a `Join` each only to wait. The `with` ends once every task has, so the tasks borrow, even mutably, what is bound outside it. A helper that forks into its caller's scope takes `Fork` in its row, not `Tasks`, and names what its tasks borrow with `inside`: a borrow parameter, or a callback parameter its tasks call (`inside(f)`: what `f` captures outlives the scope). A helper that opens its own scope around its forks (a parallel loop over a callback) names nothing. Either way the callback runs in a task, so, as a task's own code, it may wait or abort only through the executor that task runs under, the caller's `Tasks` however many scopes the helpers nest (a nested loop, a `yield_now`, a send that waits); an op of another handler it performs inside itself, and a helper that installs an executor of its own leaves its callback no edge at all. `Scope` is the one handler a library installs itself: it chooses no policy, it is the block's extent. Code that needs a task's value uses a `Join` (tutorial lesson 15).

```weir
use std::task::{Fork, Pool, Scope};

// Adds `k` to `*out` in a task of the caller's scope.
fn add_in(out: &Atomic<Int>, k: Int) with Fork inside(out) {
    fork(|| {
        let _ = out.fetch_add(k, SeqCst);
    })
}

fn main() -> Int with Alloc, Reactor, Sys, Threads {
    let total = atomic(0);
    with Pool(slots(), 2, atomic(false)) {
        with Scope(open()) { for k in 1..=4 { add_in(&total, k) } };
        event("all added")
    };
    total.load(SeqCst)
}

//> outcome: value 10
//> trace: all added
```

A loop that only computes needs no executor: the loops of `std::parallel` cut the work, wait for it and keep its order, where a hand-made one forks a task an item or counts through an `Atomic`. The function has `Parallel` in its row, and its caller chooses the threads, `with Threaded(atomic(8));` or `with Sequential;`:

```weir
use std::buf::{Buf};
use std::parallel::{Parallel, Threaded, map};

// How many steps `n` takes to reach 1 under the Collatz rule.
fn steps(n: usize) -> usize with Panic {
    let k = 0;
    while n > 1 {
        n = if n % 2 == 0 { n / 2 } else { 3 * n + 1 };
        k += 1
    };
    k
}

// The steps of each number below `n`.
fn all_steps(n: usize) -> Buf<usize> with Alloc portable, Panic, Parallel {
    map(n, |i| steps(i))
}

fn main() -> usize with Alloc, Panic, Threads {
    with Threaded(atomic(4));
    all_steps(28)[27]
}

//> outcome: value 111
//> trace:
```

## 28. A doc example is a whole program, written where a run says more than the sentence

A ` ```weir ` block in a doc comment is a program `weir test` runs (`cargo test --test std` for std's; surface.md §15), so it is written whole, as a reader would save it to `main.weir`: nothing is added to it. First its `use` lines, the documented item's module among them (a prelude type's methods need none). Then `fn main() -> T`, `T` a type the outcome line prints in full (`Int`, `usize`, `Bool`; an `Option` prints as `Some(..)`), with the row its body uses, exactly: none for pure code, since rows are written, never inferred, and `R-UnusedCap` refuses one capability too many. Then a blank line and the `//> ` lines `weir run` prints for it, `outcome:` and `trace:`. Its run is `weir test`'s, whose wall clock reads one fixed instant on every run, so an example does not print the time it reads: `weir run` would print another.
Code that touches files runs under `std::memfs::MemFs`, the simulated tree (std/fs.weir's module example), so it shows the same thing under `weir run` as under `weir test`, whose run reads the working directory's files and writes only an overlay; a program that must not run, a server or one whose `weir run` would write the host's files, is ` ```weir no_run `, only checked, with no `//> ` lines; a refusal the reader should see is ` ```weir error R-Loan `, refused by exactly that rule in the block itself (std/option.weir's `as_mut`).
A `with` of `MemFs`, `Pool` or `Evented` answers its body's value, which takes `Panic` (a body cancelled after a `stop()` has none), so an example's result is the `with`'s (`let n = with MemFs(slots()) { … };`, or `with MemFs(slots());` and the value last); `slots()` takes `Alloc`, which `main`'s row then names, under `Pool` too.
An example is the reference's, not a test: write one where a run shows what the sentence cannot (the handler or row a call needs, methods used together, an edge's result, a refusal), and none where the sentence already says everything (`is_some`, `len`); the cases belong in tests/std. It shows one value, which `main` answers (`usize` for a length) and the sentence before the block names; several values are `event` or `println` lines, never a `Bool` `&&` chain or digits packed into a number. That sentence ends in ":" and says what the run shows, or is left out where the item's own doc already says it. In the comment each line is written after `/// ` (`//! ` in a module's), the fence included. `Buf::push`'s example, as `weir test` runs it, with the length it answers:

```weir
use std::buf::{Buf};

fn main() -> usize with Alloc {
    let b: Buf<Int> = Buf::new();
    b.push(1);
    b.push(2);
    b.len()
}

//> outcome: value 2
//> trace:
```

## 29. A program's own effects: a policy its caller picks, a failure that ends the work

Declare an effect of the program's own where one of three things holds, and keep the rest plain functions over data:

- **A policy the code using it should not know, chosen once by its caller**: the store a search keeps its distances in, the bound that guides it, the instruction set a hot loop is built for (§9's `Wide` and `Narrow`). The operations the code needs are an effect, each policy a handler, and the handler is installed where the choice is made. The code is compiled once per handler (design.md §3.2), so each operation is a direct call with no test of which policy holds; an `enum` of policies matched at every operation pays a branch each time, and a policy handed down as a parameter repeats in every signature between the choice and its use. Traits are effects underneath (design.md decision 13), so a handler costs what a generic does in Rust.
- **A failure that ends the work**: a helper that cannot go on throws, with `Throw<E>` in its row and `throw(e)` where it fails, its calls read as statements, and the one caller that wants a value writes `catch(|| …)`. A helper answering `Option<Unit>` or `Result<Unit, E>` only for its callers to write `?` carries the failure in every signature and ends every path in `Some(())`. §24's rule is the other side of this: a callback handed to another function answers a `Result`, since a throw from it lands in that function's caller.
- **A sink**: what the code reports goes to `Log` (§21), progress or results as they come to a handler of the program's own.

A parse, a matrix product, a search with one way to keep what it has seen (code whose inputs are its arguments and whose result is its value) stays a function. The search below counts the fewest increments and doublings from 1 to a number; it keeps its distances in a table when it reaches a good part of the numbers and in a hash map when it reaches few of many, chosen once by `fewest`:

```weir
use std::buf::{Buf};
use std::map::{HashMap};
use std::string::{println};

// The fewest steps a search has found to each place.
effect Seen {
    // Records `d` steps to place `p` unless as few are known; whether it did.
    fallible fn improve(p: usize, d: u32) -> Bool;
}

// A table over every place, for a search that reaches most of them.
handler Table(mut best: Buf<u32>) for Seen with Free, Panic {
    fn improve(p, d) {
        let better = d < self.best[p];
        if better { self.best[p] = d };
        better
    }
}

// A hash map of the places reached, for a search that reaches few of many.
handler Sparse(mut best: HashMap<usize, u32>) for Seen with Alloc {
    fn improve(p, d) {
        let b = self.best.get_or_insert(p, u32::MAX);
        let better = d < *b;
        if better { *b = d };
        better
    }
}

// The fewest increments and doublings that take 1 to `goal`, passing no number above `limit`.
fn steps(goal: usize, limit: usize) -> Option<u32> with Seen, Alloc, Panic {
    let (now, next): (Buf<usize>, Buf<usize>) = (Buf::new(), Buf::new());
    now.push(1);
    improve(1, 0);
    let d: u32 = 0;
    while !now.is_empty() {
        for p in &now {
            if *p == goal { return Some(d) };
            for q in [*p + 1, *p * 2] { if q <= limit && improve(q, d + 1) { next.push(q) } }
        }
        now.clear();
        let t = now;
        now = next;
        next = t;
        d += 1
    }
    None
}

// The table where the search reaches a good part of the numbers, else the map: chosen once.
fn fewest(goal: usize, limit: usize) -> Option<u32> with Alloc, Panic {
    if limit <= 1 << 16 {
        let best: Buf<u32> = Buf::new();
        best.resize(limit + 1, u32::MAX);
        with Table(best) { steps(goal, limit) }
    } else {
        let best: HashMap<usize, u32> = HashMap::new();
        with Sparse(best) { steps(goal, limit) }
    }
}

fn main() with Alloc, Panic, Stdout {
    println(f"{fewest(100, 1000):?}");
    println(f"{fewest(100, 1 << 40):?}");
}

//> Some(8)
//> Some(8)
//> outcome: value ()
//> trace:
```

A test runs the same `steps` under each handler and compares the answers; a handler that counts what it records and passes each operation on (`handler Counted for Seen with Seen`, as `std::log`'s `Filter` is for `Log`) measures the search without touching it. The failure below ends the wiring of a chain at the first light given a third wire. `wire` and `chain` have `Throw<Broken>` in their rows, so `chain` calls `wire` as a statement, and `show`, the one caller that wants the outcome as a value, catches:

```weir
use std::result::{catch};
use std::string::{println};

// Why wires make no chain of lights.
enum Broken: copy {
    // A light given a third wire: a light of a chain has at most two.
    Crowded(usize),
}

// Wires light `id` once more, or throws why it cannot be.
fn wire(wires: &mut [u8; 8], id: usize) with Throw<Broken>, Panic {
    if wires[id] == 2 { throw(Crowded(id)) };
    wires[id] += 1
}

// The wires each light of `pairs` has, each pair wired to each other.
fn chain(pairs: &[(usize, usize)]) -> [u8; 8] with Throw<Broken>, Panic {
    let wires = [0u8; 8];
    for p in pairs {
        let (a, b) = *p;
        wire(&mut wires, a);
        wire(&mut wires, b)
    }
    wires
}

// Prints how many lights end the chain `pairs` makes, or why it makes none.
fn show(pairs: &[(usize, usize)]) with Panic, Stdout {
    match catch(|| chain(pairs)) {
        Ok(w) => {
            let ends = 0;
            for i in 0..8 { if w[i] == 1 { ends += 1 } };
            println(f"{ends} ends")
        },
        Err(Crowded(id)) => println(f"light {id} has a third wire"),
    }
}

fn main() with Panic, Stdout {
    show(&[(0, 1), (1, 2), (2, 3)]);
    show(&[(0, 1), (1, 2), (1, 3)]);
}

//> 2 ends
//> light 1 has a third wire
//> outcome: value ()
//> trace:
```

## 30. An inline hint is kept with a measurement

LLVM inlines a call where its cost model finds it cheap enough. Large `-O` builds compile in parallel, making small and inline-hinted helpers available to callers across units. Most programs need no hint. A `-g` or `--remarks` build keeps one module: use it to locate a call, then measure the build you ship. The `WEIR_CLANG` wrapper of docs/debugging.md ("Why a call was or was not inlined") prints LLVM's cost for each call against its threshold (`cost=240, threshold=225`). `#[inline]` raises the threshold for that function's calls, which is enough for a helper just past it; then compare the two builds with `perf stat -e instructions:u,cycles:u`, interleaved, and keep the hint only if the program gains. In Advent of Code 2026, day 9's `Board::beside` (cost 240), written so, took 5% of a solve's cycles for 3% more instructions, and day 12's `BinaryHeap::push` (cost 310), std's one hint, took 4.4% of its instructions and 2.5% of its cycles. A hint can lose as well as gain, even on one function (§9's `load_tail` and `split`), which is why each one needs its row.

```weir
// A board of `width` columns, a border of walls around it.
struct Board {
    width: usize,
    walls: [Bool; 16],
}

impl Board {
    // The tile beside tile `i` on side `k`: called at every step of a walk, and just past what
    // LLVM inlines unasked.
    #[inline]
    fn beside(&self, i: usize, k: u8) -> usize with Panic {
        let stride = self.width + 2;
        match k {
            0 => i - stride,
            1 => i + 1,
            2 => i + stride,
            _ => i - 1,
        }
    }

    // The open tiles beside tile `i`.
    fn open(&self, i: usize) -> Int with Panic {
        let n = 0;
        for k in 0..4 { if !self.walls[self.beside(i, k)] { n += 1 } };
        n
    }
}

fn main() -> Int with Panic {
    let w = true;
    let o = false;
    let b = Board { width: 2, walls: [w, w, w, w, w, o, o, w, w, o, w, w, w, w, w, w] };
    b.open(5) + b.open(6)
}

//> outcome: value 3
//> trace:
```

`#[inline(always)]` is for a helper past even the raised threshold, where the measurement says inlining it everywhere pays; it is still a hint. LLVM keeps a call to a function compiled with CPU features its caller lacks, and a recursive call, and `weir build -O --remarks` lists each such call at its line; an `always` mark that would grow one function or the whole program past the build's budget, or that sits in a recursion through other code inlined at every call, is inlined as `#[inline]` instead, with a note on stderr naming it (docs/commands.md "Inline hints"). `#[inline(never)]` keeps a heavy, rarely taken path (a report, a slow fallback) out of a hot caller, when a measurement shows the caller paying for it. A hint is no interface: it changes nothing `weir check`, `weir run` or `weir test` reports, and `weir build` without `-O` (and `weir test --native`) drops it, so measure a `weir build -O` binary.

Do not hint by habit: LLVM inlines small functions unasked, and Rust's reason to write `#[inline]` on a small `pub fn`, making it available to other crates, does not exist here. Do not put `always` on every helper of a kernel: inlined chains multiply what the build compiles, and a copy at every call can cost more cycles than the call did. And a hint on a function of yours does not inline the functions it calls: a caller cannot ask for a call to std's or a package's function to be inlined, and an `always` wrapper around the call inlines the wrapper only.

## 31. A variant names its fields; a changed copy is `..base`

A variant whose payload needs names to be read has them: `Move { by: Int, times: Int }`, not `Move(Int, Int)` with a comment, and not a struct declared only to be `Move`'s payload, which gives the arm a second name to unwrap and the reader a second declaration to find. One field whose type says what it is needs no name (`Num(Int)`, `Add(Box<Expr>, Box<Expr>)`). A payload stays a struct where something beyond the variant takes it whole: a function's parameter, a second variant, or a box around it, which keeps a large variant from sizing every value of the enum (`If(Box<IfExpr>)`).

A variant is written bare where one `enum` in scope has the name. A pattern looks it up in the type it matches; an expression does not, so with `Nil` in `Op` and in `Value`, `Nil =>` is read and `xs[i] = Nil` is S-Name, wanting `Value::Nil`. A type's name wins too: `Int(3)` is the built-in type, and a `struct Table` hides a variant `Table`. A program with several enums, tokens, a tree, instructions and values, gives each names of its own before the first line: `Integer` and not `Int`, `LoadNil` beside `Nil`.

A value like another but for a field or two is `..base`. The literal then says what changes, and a field added later is carried over instead of failing every copy written by hand.

```weir
enum Step {
    Wait,
    Move { by: Int, times: Int },
    Say { text: Str, loud: Bool },
}

struct State: copy {
    at: Int,
    said: Int,
}

fn after(s: State, step: &Step) -> State {
    match step {
        Wait => s,
        Move { by, times } => State { at: s.at +% *by *% *times, ..s },
        Say { loud: true, .. } => State { said: s.said +% 2, ..s },
        Say { .. } => State { said: s.said +% 1, ..s },
    }
}

fn main() -> Int {
    let steps = [Move { by: 3, times: 4 }, Wait, Say { text: "here", loud: true }];
    let s = State { at: 0, said: 0 };
    for step in &steps { s = after(s, step) };
    s.at *% 10 +% s.said
}

//> outcome: value 122
//> trace:
```

Where the value itself is to change, assign the field (`s.at = 3`): an update builds a new value, and one that owns something is consumed by it. Give every field by hand where a new field must be thought about at that place, as in a conversion between two forms of one thing.

## 32. A path the command line names is opened with `named`

`std::fs::named(path)` answers the directory a path lies in and the path beneath it, wherever it is, so a tool takes `/abs/file`, `../file` and `--out=/tmp/x` as any other does. `cwd()` is for the files a program chooses itself: its `Dir` refuses a path that leaves it, `LeavesDirectory`. A path no argument names (one read from a config file) takes a `--dir`, since whoever ran the program did not choose it.

```weir
use std::env::{args};
use std::error::{ErrorKind};
use std::fs::{Blocking, named};
use std::string::{eprintln, println};

fn size(path: &[u8]) -> Result<usize, ErrorKind> with Sys, Alloc {
    with Blocking;
    let (dir, rest) = named(path)?;
    Ok(dir.read_all(rest)?.len())
}

fn main() -> ExitCode with Sys, Env, Alloc, Stdout, Stderr {
    let status = ExitCode::SUCCESS;
    for path in &args() {
        match size(path) {
            Ok(n) => println(f"{n} {path}"),
            Err(e) => {
                eprintln(f"size: {path}: {e}");
                status = ExitCode::FAILURE
            },
        }
    };
    status
}

//> outcome: exit 0
//> trace:
```

## 33. A value belongs to a region, not to the handler that allocated it

A `Buf` names the region it is in, and any `Alloc` that serves this region may grow it or free it. A handler written `for Alloc in up` serves `up`'s region. So a `Buf` allocated under one such handler may grow under another and be freed by a third. That is safe: each hands the block on to `up`. But a quota or an account kept in the handler counts what passes through it, not what it handed out. Below, `first` counts a block that is given back elsewhere, and never returns to 0.

An account that must balance needs one of two things: the handler in scope for the value's whole life, or a region of its own for the work. An arena made under the handler takes its storage through it, and gives all of it back when the arena ends.

An arena has no `reset`. Ending it and making another is the reset: `round` makes one at each call. The end is what lets R-Escape refuse a value kept from an earlier round.

```weir
use std::buf::{Buf};
use std::string::{println};

// Counts the blocks taken through it, less those given back through it.
handler Tally(mut live: &mut Int) for Alloc in up with up: Alloc, Panic {
    tail fn alloc(layout) {
        *self.live += 1;
        up.alloc(layout)
    }
    fn free(m) {
        *self.live -= 1;
        up.free(m)
    }
    ..up
}

// The work in a region of its own: what it takes comes through the tally, and goes back at the end.
fn round(live: &mut Int, n: usize) -> usize with Alloc {alloc: tail}, Panic {
    with Tally(live);
    let own = arena();
    with own {
        let xs: Buf<Buf<usize>> = Buf::new();
        for i in 0..n { xs.push(Buf::from_slice(&[i, i + 1])) };
        xs.iter().map(|x| x.len()).sum()
    }
}

fn main() with Alloc, Panic, Stdout {
    let (first, second) = (0, 0);
    let v: Buf<Int> = with Tally(&mut first) { Buf::from_slice(&[1]) };
    with Tally(&mut second) { v.push(2) };
    destroy v;
    println(f"made under one: {first}, grown under another: {second}");
    let live = 0;
    for n in 1..4 { println(f"{round(&mut live, n)} numbers, {live} blocks left") }
}

//> made under one: 1, grown under another: 0
//> 2 numbers, 0 blocks left
//> 4 numbers, 0 blocks left
//> 6 numbers, 0 blocks left
//> outcome: value ()
//> trace:
```

## 34. What std says in a call: a value taken, a chain, a run

A loop that follows links, one that measures a run of equal keys, and a copy of a buffer that is about to go each have a call that says what they do. `take` moves a value out from behind a `&mut`. `successors` pulls the next link as the loop asks for it and borrows what the links are in until the loop ends, so a body that writes there stays a `while`. `collect_exact` takes its storage once, from the length the iterator knows.

```weir
use std::buf::{Buf};
use std::default::{take};
use std::iter::{successors};
use std::map::{HashMap};
use std::string::{String, println};

struct Dir: copy {
    name: Str,
    within: Option<usize>,
}

struct Batch {
    lines: Buf<String>,
}

impl Batch {
    // What was gathered; an empty buffer stays in its place.
    fn send(&mut self) -> Buf<String> with Alloc {
        take(&mut self.lines)
    }
}

// The path of `dirs[n]`, from the root down.
fn path(dirs: &[Dir], n: usize) -> String with Alloc, Panic {
    let up: Buf<usize> = successors(Some(n), |n| dirs[n].within).collect();
    let out = String::new();
    for &k in up.iter().rev() { out.push_fmt(f"/{dirs[k].name}") };
    out
}

fn main() with Alloc, Panic, Stdout {
    let dirs = [
        Dir { name: "usr", within: None },
        Dir { name: "lib", within: Some(0) },
        Dir { name: "std", within: Some(1) },
    ];
    let b = Batch { lines: Buf::new() };
    for n in 0..dirs.len() { b.lines.push(path(&dirs, n)) };
    let sent = b.send();
    let sizes: Buf<usize> = sent.iter().map(|s| s.byte_len()).collect_exact();
    println(f"{sent.len()} sent, {b.lines.len()} left, {sizes:?}");

    // Sorted by their line.
    let marks = [(1, "a"), (3, "b"), (3, "c"), (7, "d")];
    for run in marks.chunk_by(|a, b| a.0 == b.0) { println(f"line {run[0].0}: {run.len()}") };
    println(f"{marks.equal_range_by(|m| m.0.cmp(&3)):?}");

    let owner: HashMap<Buf<u8>, usize> = HashMap::new();
    for s in sent.into_iter(), n in 0.. {
        // The map keeps the bytes the text had.
        if owner.try_insert(s.into_bytes(), n).is_err() { println("a path twice") }
    };
    println(f"{owner.get_view(b"/usr/lib").copied():?}")
}

//> 3 sent, 0 left, [4, 8, 12]
//> line 1: 1
//> line 3: 2
//> line 7: 1
//> [(3, "b"), (3, "c")]
//> Some(1)
//> outcome: value ()
//> trace:
```

## 35. Many files, read on many threads

A thread that reads a file waits for the kernel, so the files are shared out among threads and each makes its own system calls. Which of three shapes:

| The program | Write |
|---|---|
| has a list of files, and can show the answers a batch at a time | `std::parallel::map` over the list. No executor, no channel, and the answers are in the order of the list |
| shows answers while it still finds files | tasks under `std::task::Pool` with a `std::sync::Channel` between them: one walks and sends paths, some tens to a message, the others receive, read and send what they made |
| waits for sockets too | `std::net::Evented`, whose `Net` in a row serves files as well. For files alone it costs more: each open, read and close is a trip through the reactor |

In the first two the item or the task begins `with Blocking;`, `std::fs`'s handler of one system call an operation, and the row of the function around it has `Sys`. The `Fs` of that function's own row is refused there, R-Envelope in the loop and R-Held in a task: it may be one whose operations wait on an executor, which the loop has not and the task cannot know to be its own. A `Dir` opened outside is borrowed by all of them.

The work on one file is a function `with Alloc, Fs local` (§37). A test runs it over `MemFs`, with no thread.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Blocking, Dir, Fs, Walk, cwd};
use std::memfs::{MemFs, root};
use std::parallel::{Parallel, Threaded, map};
use std::scan::{count};
use std::string::{eprintln, println};
use std::test::{assert_eq, assert_ok};
use std::thread::{cpu_count};

// The files beneath `at` whose names end in `end`.
fn files(dir: &Dir, at: &[u8], end: &[u8]) -> Result<Buf<Buf<u8>>, ErrorKind> with Alloc, Fs local {
    let found: Buf<Buf<u8>> = Buf::new();
    let walk = Walk::new(at);
    while let Some(e) = walk.next(dir)? {
        if e.kind.is_file() && e.path.ends_with(end) { found.push(Buf::from_slice(e.path)) }
    };
    Ok(found)
}

// The work on one file. It names `Fs`, so a test runs it over files in memory.
fn lines(dir: &Dir, path: &[u8]) -> Result<usize, ErrorKind> with Alloc, Fs local {
    Ok(count(&dir.read_all(path)?, 0, b'\n'))
}

// The answers are in the order of `paths`, however many threads there are.
fn all_lines(dir: &Dir, paths: &[Buf<u8>]) -> Buf<Result<usize, ErrorKind>> with
    Alloc portable,
    Panic,
    Parallel,
    Sys portable,
{
    map(paths.len(), |i| {
        with Blocking;
        match paths.get(i) {
            Some(path) => lines(dir, path),
            None => Err(NotFound),
        }
    })
}

fn main() -> ExitCode with Alloc, Panic, Stderr, Stdout, Sys, Threads {
    with Blocking;
    with Threaded(atomic(cpu_count()));
    let dir = cwd().expect("a working directory");
    let paths = files(&dir, b".", b".md").expect("the files listed");
    let status = ExitCode::SUCCESS;
    // A thousand at a time, so that the first answers show before the last file is read.
    for some in paths.chunks(1000) {
        for path in some, n in &all_lines(&dir, some) {
            match n {
                Ok(n) => println(f"{n} {path}"),
                Err(e) => {
                    eprintln(f"{path}: {e}");
                    status = ExitCode::FAILURE
                },
            }
        }
    };
    status
}

#[test]
fn counts_lines() with Alloc, Loopback, Panic {
    with MemFs(slots());
    let dir = root().expect("a root");
    dir.create_dir_all(b"docs/old").expect("docs");
    dir.write_all(b"docs/old/a.md", b"1\n2\n").expect("a written");
    dir.write_all(b"docs/b.txt", b"1\n").expect("b written");
    let found = assert_ok(files(&dir, b"docs", b".md"));
    assert_eq(lines(&dir, &found[0]), Ok(2));
    assert_eq(found.len(), 1);
    assert_eq(&found[0][..], b"docs/old/a.md")
}
//> outcome: exit 0
//> trace:
```

`all_lines` has `Sys portable` in its row since its items run on other threads. An item answers its value, a `Result` where it may fail, and the code after the loop prints: what items print themselves comes in any order.

The second shape, a search that prints what it finds while the walk goes on. `Lanes` stands outside the `with`, and every task borrows it. The last task that can send closes `texts`, which ends the loop of the body:

```weir
use std::buf::{Buf};
use std::fs::{Blocking, Dir, Fs, Walk, cwd};
use std::io::{StdoutWrite, write_all};
use std::string::{String, append_fmt};
use std::sync::{Channel};
use std::task::{Pool, Tasks};
use std::thread::{cpu_count};

// What the tasks hand each other: 32 paths at a time, and the lines found in them.
struct Lanes {
    runs: Channel<Buf<Buf<u8>>>,
    texts: Channel<Buf<u8>>,
    // The tasks that may still send a text; the last one closes `texts`.
    left: Atomic<usize>,
}

impl Lanes {
    fn walk(&self, dir: &Dir) with Alloc, Fs local, Lock, Tasks {
        let walk = Walk::new(b".");
        let run: Buf<Buf<u8>> = Buf::new();
        loop {
            match walk.next(dir) {
                Ok(Some(e)) => if e.kind.is_file() { run.push(Buf::from_slice(e.path)) },
                Ok(None) => break,
                // A directory that cannot be read: the walk goes on after it.
                Err(e) => {
                    let line = String::from_fmt(f"{walk.path()}: {e}\n");
                    let _ = self.texts.send(line.into_bytes());
                },
            };
            if run.len() == 32 && self.runs.send(replace(&mut run, Buf::new())).is_err() { break }
        };
        let _ = self.runs.send(run);
        self.runs.close();
        self.done()
    }

    fn search(&self, dir: &Dir, word: &[u8]) with Alloc, Fs local, Lock, Panic, Tasks {
        while let Some(run) = self.runs.recv() {
            let text: Buf<u8> = Buf::new();
            for path in &run { look(dir, path, word, &mut text) };
            if self.texts.send(text).is_err() { break }
        };
        self.done()
    }

    fn done(&self) with Lock, Tasks {
        if self.left.fetch_sub(1, SeqCst) == 1 { self.texts.close() }
    }
}

// The lines of one file that hold `word`.
fn look(dir: &Dir, path: &[u8], word: &[u8], out: &mut Buf<u8>) with Alloc, Fs local, Panic {
    match dir.read_all(path) {
        Ok(text) => for line in text.lines(), n in 1.. {
            if line.find(word).is_some() { append_fmt(out, f"{path}:{n}: {line}\n") }
        },
        Err(e) => append_fmt(out, f"{path}: {e}\n"),
    }
}

fn main() with Alloc, Lock, Panic, Reactor, Stdout, Sys, Threads {
    with Blocking;
    with StdoutWrite;
    let dir = cwd().expect("a working directory");
    let jobs = cpu_count();
    let lanes = Lanes { runs: Channel::new(64), texts: Channel::new(64), left: atomic(jobs + 1) };
    with Pool(slots(), jobs + 1, atomic(false)) {
        spawn(|| {
            with Blocking;
            lanes.walk(&dir)
        });
        for _ in 0..jobs {
            spawn(|| {
                with Blocking;
                lanes.search(&dir, b"TODO")
            })
        };
        while let Some(text) = lanes.texts.recv() {
            let _ = write_all(&text);
        }
    }
}

//> outcome: value ()
//> trace:
```

The lines of a run stay together and the runs come in any order. To keep the order of the walk, number the runs and hold a text back until those before it are written, as examples/find/ordered.weir does.

## 36. Several programs at once

A task that waits for a child holds its thread, so a `Pool` of `jobs` threads runs `jobs` children at once and keeps the others waiting. As in §35 the handlers stand in the task, here two: `std::fs::Blocking` and `std::command::Blocking`.

```weir
use std::buf::{Buf};
use std::command::{Blocking, Command, ExitStatus, Program, search_path};
use std::device::{OPEN_CREATE, OPEN_WRITE, op_close, op_openat, op_write_at, sys_run};
use std::error::{ErrorKind};
use std::fs;
use std::fs::{Dir, cwd};
use std::string::{println};
use std::task::{Pool, Scope};

// Runs `cc -c FILE` for each of `files`, at most `jobs` at once: how each ended, in their order.
fn compile(
    cc: &Program,
    dir: &Dir,
    files: &[&[u8]],
    jobs: usize,
) -> Buf<Result<ExitStatus, ErrorKind>> with Alloc, Lock, Panic, Reactor, Sys, Threads {
    let room: Buf<Result<ExitStatus, ErrorKind>> = Buf::new();
    room.resize(files.len(), Err(Interrupted));
    let ends = mutex(room);
    with Pool(slots(), jobs, atomic(false)) {
        with Scope(open());
        for &file in files, i in 0.. {
            fork(|| {
                with fs::Blocking;
                with Blocking;
                let ran = Command::new(b"cc").args(&[b"-c", file]).output(cc, dir, 1 << 16, None);
                let end = ran.map(|o| o.status);
                ends.with_lock(|all| { all[i] = end })
            })
        }
    };
    ends.with_lock(|all| replace(all, Buf::new()))
}

fn main() with Alloc, Lock, Panic, Reactor, Stdout, Sys, Threads {
    with fs::Blocking;
    with Blocking;
    let dir = cwd().expect("a directory");
    dir.mkdir(b"bin").expect("a directory of programs");
    make(&dir);
    let cc = search_path().expect("a search path").find(b"cc").expect("cc on PATH");
    println(f"{compile(&cc, &dir, &[b"a.c", b"b.c", b"c.c"], 2):?}")
}

// A compiler for this example: under `weir run` a program is a script of the simulated device.
fn make(dir: &Dir) with Sys {
    if let Ok(f) = sys_run(op_openat(dir.fd(), b"bin/cc", OPEN_WRITE | OPEN_CREATE, 0o755)) {
        let _ = sys_run(op_write_at(&f, b"#!sim\nout ok\nexit 1\n", 0));
        let _ = sys_run(op_close(f));
    }
}
//> [Ok(Code(1)), Ok(Code(1)), Ok(Code(1))]
//> outcome: value ()
//> trace:
```

Under `weir run` a program is a script of the simulated device; `main` writes one, and a real program has only `search_path`.

What a child wrote leaves its `Output` by a pattern, `Ok(Output { stdout, .. }) => stdout`.

Two things about a function that installs an executor, as `compile` does:

- **What it answers.** `compile`'s result leaves through a `Mutex` made before the `with`. Where the `with` itself answers a value that owns memory, `with Pool(…) { total(xs) }` with a `Buf` for its answer, the row says `Alloc {alloc: tail}`, an allocator that does not fail; so does the row of each `pub fn` that calls it. Without it the refusal is S-Unwind, "bind the call that may abort before moving", and no binding helps.
- **What it cannot delegate.** A helper with `Fork` in its row may start a task that computes, not one that waits: R-Held, since no row says that the helper's `Net` or `Clock` is the executor behind its `Fork`. Keep the `fork` where the scope is opened, and give the task's body a function of its own.

## 37. The row of a function over files

| Who runs it | A private function | A `pub fn` |
|---|---|---|
| one thread, or a task or a parallel item that has its own `Blocking` | `Alloc, Fs local` | `Alloc portable, Fs local portable` |
| tasks of `std::net`'s executors, `Net` in the caller's row | `Alloc, Fs` | `Alloc portable, Fs`, and `portable` after whatever else it uses |

The first line is right for nearly every program of files: the only thing it gives up is a caller with `Net`, which is R-Bound at the call.

**`local`** says that the function goes on in the thread it started in. A bare `Fs` may be served by an executor that moves a waiting task to another thread, so everything held across a read must be able to move: `BufWrite`, which writes through a `&mut`, is not, and R-Bound asks for `Write: portable`, which nothing can give. `Fs local` ends that.

**`portable`** after an effect says that its handler may serve several threads, which std's file operations ask of `Alloc` and `Fs`. A private function's words are worked out from its body. A `pub fn` is checked against its signature alone and has to say them, so what passed becomes R-Bound when `pub` is added. The `help:` line has the right word, a word at a time. Name the row and the words are said once (in the functions that use all of it: one that only writes files has `Fs local portable` alone, or R-UnusedCap); where a message about a named row offers `Files local portable`, change the entry within `Files`.

```weir
use std::buf::{Buf};
use std::error::{ErrorKind};
use std::fs::{Dir, Fs};
use std::io::{BufWrite, Write, write_fmt};
use std::memfs::{MemFs, root};
use std::string::{print};

// What a `pub fn` over files uses, said once.
pub row Files = Alloc portable, Fs local portable;

pub fn sizes(dir: &Dir) -> Result<Unit, ErrorKind> with Files, Write {
    for entry in &dir.read_dir()? {
        let name = entry.file_name();
        write_fmt(f"{name}: {size(dir, name)?}\n")?
    };
    Ok(())
}

// Private: the plain words.
fn size(dir: &Dir, name: &[u8]) -> Result<usize, ErrorKind> with Alloc, Fs local {
    Ok(dir.read_all(name)?.len())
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

//> a: 3
//> b: 5
//> outcome: value ()
//> trace:
```

More words come from the messages:

- `Alloc {alloc: tail} portable`, in a function that calls itself and reads files, and in every `pub` caller: its frames are taken from the `Alloc`, which must not fail there.
- `Net portable migrates cross inside(Alloc)` beside `Alloc {alloc: tail} portable`, in a `pub fn` that starts tasks under `Net`: the tasks allocate, so the `Alloc` must outlive the executor.
- `Throw<Error> migrates`, in a `pub fn` that a `catch` calls, where `Error` owns memory. An error of numbers and `ErrorKind`s needs nothing.
- `f: fn(usize) with Write any`, a callback handed a `Write` whose body calls a `pub fn`: `pub` supplies the `any`, a callback's type has to write it.

## 38. Two fields of one struct at once

The checker follows fields through a loop and through the arguments of one call. It does not follow them through a closure, nor through a `let` that borrows an element of a `Buf`.

| | |
|---|---|
| `for x in &self.a { self.b.add(x) }`, and `self.note(x)` where `note` writes other fields than `a` | accepted |
| `join(&self.a, &mut self.b)`, `self.b.extend(self.a.iter().copied())` | accepted |
| `each(&self.a, \|x\| self.b.add(x))`, `self.a.retain(\|x\| self.b.has(x))`, `self.a.sort_by(…)` with `self.b` in the closure | R-Loan, in a `let` for each field and in `let S { a, b } = self;` too |
| `let l = &mut self.rows[i]; l.a.extend_from_slice(&l.b)` | R-Loan |
| `for x in self.view() { self.b.add(x) }`, `view` a method that answers `&self.a` | R-Loan: `view` borrows all of `self`. Name the field |

For what is refused, in this order: a `for` loop in place of the closure; a free function that takes the two fields, with the closure inside it; a method of the element, `self.rows[i].join()`; a number the closure counts in a local, stored after the call; and `let a = take(&mut self.a);` (`std::default`), the work, `self.a = a`, where the call needs all of `self`.

```weir
use std::buf::{Buf};
use std::string::{println};

struct Team {
    wins: Buf<u32>,
    losses: Buf<u32>,
}

impl Team {
    // Two fields of the element: a method of it, not a `let` in `League`.
    fn swap_sides(&mut self) {
        swap(&mut self.wins, &mut self.losses)
    }

    fn total(&self) -> u32 with Panic {
        self.wins.iter().copied().sum()
    }
}

struct League {
    teams: Buf<Team>,
    totals: Buf<u32>,
    // The numbers of the teams, the best first.
    order: Buf<usize>,
    changes: usize,
}

// The closure reads one list while the call writes the other: a function given both.
fn sort_by_total(order: &mut Buf<usize>, totals: &[u32]) with Panic {
    order.sort_by(|a, b| totals[*b].cmp(&totals[*a]))
}

impl League {
    fn note(&mut self, total: u32) with Alloc, Panic {
        self.totals.push(total);
        self.changes += 1
    }

    fn count(&mut self) with Alloc, Panic {
        self.totals.clear();
        // The loop holds `teams`; `note` writes other fields.
        for team in &self.teams { self.note(team.total()) }
    }

    fn rank(&mut self) with Panic {
        sort_by_total(&mut self.order, &self.totals)
    }

    fn turn(&mut self, i: usize) with Panic {
        self.teams[i].swap_sides()
    }
}

fn main() with Alloc, Panic, Stdout {
    let teams: Buf<Team> = Buf::new();
    teams.push(Team { wins: Buf::from_slice(&[1, 2]), losses: Buf::from_slice(&[9]) });
    teams.push(Team { wins: Buf::from_slice(&[4]), losses: Buf::from_slice(&[0]) });
    let l = League { teams, totals: Buf::new(), order: Buf::from_slice(&[0, 1]), changes: 0 };
    l.count();
    l.rank();
    println(f"{l.order:?} after {l.changes}");
    l.turn(0);
    l.count();
    l.rank();
    println(f"{l.order:?} after {l.changes}")
}

//> [1, 0] after 2
//> [0, 1] after 4
//> outcome: value ()
//> trace:
```

**What an answer borrows.** A function that takes two references and answers one is taken to have borrowed both, and the refusal comes at a later use, R-Loan or R-Escape, where nothing speaks of the signature. `&{text} [u8]` says which: `text` alone. Write it for each helper of a parser that takes a text and a place, and for `fn entry(db: &mut Db, key: &[u8]) -> &{db} mut Entry`; in a method, `&{self} T`. Without it below, the second call of `word` ends `first`.

```weir
use std::string::{println};

// The next word of `text` from `at` on, which moves past it. The word borrows `text` alone.
fn word(text: &[u8], at: &mut usize) -> &{text} [u8] {
    let rest = text.get_range(*at, text.len()) ?? b"";
    let end = rest.find_byte(b' ') ?? rest.len();
    *at = *at +| end +| 1;
    rest.get_range(0, end) ?? rest
}

fn main() with Stdout {
    let at = 0;
    let first = word(b"let there be", &mut at);
    let second = word(b"let there be", &mut at);
    println(f"{second} {first}")
}

//> there let
//> outcome: value ()
//> trace:
```

## 39. Objects that point to one another

Ownership is a tree. Choose by what the links do:

| The objects | Write |
|---|---|
| a tree that is built, read and dropped, its depth bounded | an `enum` of `Box` and `Buf` |
| a tree only ever read in order, such as a document | one `Buf` of nodes in the order they open, each with the index after its last descendant: a pass is a loop, and to skip a node is an assignment |
| links up, across or round: a DOM, a graph, the objects of an interpreter | a `Table<NodeId, Node>` (`std::id`) that owns the nodes; a link is a `NodeId`, which is `copy` |
| parts shared and never changed | `Rc<T>`; a cycle of them is never freed |
| all made in one phase and gone with it | either of the first two in an `arena()` (§33) |

A walk of a `Box` tree is a recursion, and a recursion a hundred thousand levels deep can end the stack, `halt "stack overflow"`. Where the input decides the depth, let the parser refuse more than some hundreds, or take a form with places and keep the walk's own list, as `size` does.

A place borrows nothing, so a method holds one while it changes the table, which it could not do with a `&Node`. In return the checker does not know a wrong place. A node that is taken out leaves its row: assign an empty node there, which drops what the old one owned, and keep the row's number in a `Buf` of free ones. A place kept from before then names the next node in that row, so take links out with the node, or keep a count beside each row and in each link and compare them.

```weir
use std::buf::{Buf};
use std::id::{DeriveId, Id, Table};
use std::string::{String, println};

// A place in `Tree::nodes`: `copy`, so links may go up, down and round.
struct NodeId(pub u32): copy;

impl Id for NodeId = DeriveId;

struct Node {
    name: String,
    parent: Option<NodeId>,
    children: Buf<NodeId>,
}

struct Tree {
    nodes: Table<NodeId, Node>,
}

impl Tree {
    fn add(&mut self, parent: Option<NodeId>, name: Str) -> NodeId with Alloc, Panic {
        let node = Node { name: String::from_str(name), parent, children: Buf::new() };
        let id = self.nodes.push(node);
        if let Some(p) = parent { self.nodes.at_mut(p).children.push(id) };
        id
    }

    // The names from the root down to `id`.
    fn path(&self, id: NodeId) -> String with Alloc, Panic {
        let node = self.nodes.at(id);
        let text = node.parent.map(|p| self.path(p)) ?? String::new();
        text.push_fmt(f"/{node.name}");
        text
    }

    // How many nodes are beneath `id`, itself among them. No depth of tree can end the stack.
    fn size(&self, id: NodeId) -> usize with Alloc, Panic {
        let todo = Buf::from_slice(&[id]);
        let n = 0;
        while let Some(id) = todo.pop() {
            n += 1;
            todo.extend_from_slice(&self.nodes.at(id).children)
        };
        n
    }
}

fn main() with Alloc, Panic, Stdout {
    let tree = Tree { nodes: Table::new() };
    let root = tree.add(None, "src");
    let check = tree.add(Some(root), "check");
    let loans = tree.add(Some(check), "loans");
    tree.add(Some(root), "main");
    println(f"{tree.path(loans)} {tree.size(root)}")
}

//> /src/check/loans 4
//> outcome: value ()
//> trace:
```
