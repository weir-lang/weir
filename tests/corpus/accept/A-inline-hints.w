// corpus.md §5.M.4 A-inline-hints ✅ (grammar) An inline hint before a function, a generic one, a `pub` one, `main` and a handler clause of each kind (`tail`, `fallible`, `once`, `linear`, `raise`, `terminal`), on its own line, on the item's or with a comment between: native code's alone, so the verdict and the run are the unhinted program's

// No rule reads a hint (docs/syntax.md): the checker, the interpreter and `weir kernel` see this program as they see it with the hints blank. `(5 + 1) * 2`, twice, is 24.
//~ OUTCOME value 24
effect Ask { tail op get(x: Int) -> Int; fallible op half(x: Int) -> Int; once op hop() -> Unit; linear op step() -> Unit; }
handler H for Ask {
    #[inline(always)]
    tail get(x: Int) { x +% 1 }
    #[inline(never)]
    fallible half(x: Int) { x +% x }
    #[inline]
    once hop() cont k { resume k(()) }
    #[inline(never)]
    linear step() cont k { resume k(()) }
}
handler Catch for Throw {
    #[inline]
    raise throw(m: Str) { () }
}
handler Die[p: Process] for Fatal {
    #[inline(never)]
    terminal fatal(m: Str) { p.abort() }
}
#[inline] fn id<T>(x: T) -> T { x }
#[inline(always)]
// A comment between a hint and its function.
pub fn twice(x: Int) -> Int { x +% x }
#[inline(never)]
fn ask[a: Ask](x: Int) -> Int { a.hop(); a.step(); a.half(a.get(x)) }
fn quit[t: Throw]() -> Unit { t.throw("done") }
fn guard[f: Fatal](x: Int) -> Int { if x < 0 { f.fatal("negative") } else { x } }
#[inline(never)]
fn main[pr: Process]() -> Int {
    with c = Catch { quit[c]() };
    let n = with h = H { ask[h](id<Int>(5)) };
    with d = Die[pr] { guard[d](twice(n)) }
}
