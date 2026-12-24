// corpus.md §5.K.14 R-with-fn-value-clause ❌ W-FnValue clause 3: where a clause's value may be the `with`'s, a closure it gives names no one code, the body's or the clause's
// `f()` ran the `abort`'s closure in the interpreter and the body's natively. A-with-closure-no-cap's `with` gives its body's closure alone.
//~ ERROR W-FnValue @10
//~ ERROR W-FnValue @11
//~ ERROR W-FnValue @12
effect Q { fallible op q() -> Int; once op s() -> Int; }
handler Aborts for Q { fallible q() { abort(|| -> Int { 5 }) } once s() cont k { resume k(1) } }
handler Drops for Q { fallible q() { abort(|| -> Int { 4 }) } once s() cont k { cancel k; || -> Int { 5 } } }
fn main() -> Int {
    let f = with h = Aborts { let n = h.q(); || -> Int { 6 } };
    let g = with h = Drops { let n = h.s(); || -> Int { 6 } };
    f() +% g()
}
