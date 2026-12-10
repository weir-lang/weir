// corpus.md §5.C A-closure-root-cap-callee-handler ✅ R-Call: a closure's capability parameter of a root effect is what each call supplies, a callee's own handler included, not the root's: natively too
// `catch_panic` supplies its `raise` handler for the literal's `p`, and `main` its own for `f`'s `q`; each panic ends in the handler supplied (decision 1024; natively both halted with the root's `Panic` before: `halt "boom"`).
//~ OUTCOME value 15
//~ TRACE boom, bang
handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
fn catch_panic<T: linear>(f: fn[p: Panic]() -> T) -> Result<T, Str> { with h = CatchPanic<T> { Ok<T, Str>(f[h]()) } }
fn main() -> Int {
    let r = catch_panic<Int>(fn[p: Panic] || -> Int { p.panic("boom") });
    let a = match r { Ok(x) => x, Err(m) => 7 };
    let f = fn[q: Panic] || -> Int { q.panic("bang") };
    let s = with h = CatchPanic<Int> { Ok<Int, Str>(f[h]()) };
    let b = match s { Ok(x) => x, Err(m) => 8 };
    a +% b
}
