// corpus.md §5.C A-closure-own-cap-abort-callee-handles ✅ R-Call: a closure's A edge through its own capability parameter is taken where that parameter is supplied, so a callee that supplies a handler catching it does not abort, and its caller's unguarded needs-drop value is fine (`catch_panic`)
// `catch_panic` supplies its own `raise` handler for the closure's `p`: the panic ends inside it (decision 1020; W-ExplicitDrop before; value 7, trace `boom, drop:guard`).
//~ OUTCOME value 7
//~ TRACE boom, drop:guard
struct Guard: destruct {} drop { event("drop:guard") }
handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
fn catch_panic<T: linear>(f: fn[p: Panic]() -> T) -> Result<T, Str> { with h = CatchPanic<T> { Ok<T, Str>(f[h]()) } }
fn main() -> Int {
    let g = Guard {};
    let r = catch_panic<Int>(fn[p: Panic] || -> Int { p.panic("boom") });
    let v = match r { Ok(x) => x, Err(m) => 7 };
    destroy g;
    v
}
