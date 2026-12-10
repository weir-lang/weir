// corpus.md §5.P.2 R-extern-body-callback-envelope ❌ R-Envelope

// An extern's callback envelopes are its body's, as a function's are (R-Envelope, decision 311): `call_cu` holds the linear `v` across `cb()`, so `cb`'s envelope excludes A, and the closure that throws is outside it. Before, the extern body's inferred envelopes were dropped and the call admitted every edge the ABI does.
//~ ERROR R-Envelope @15
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
extern "C-unwind" fn call_cu(cb: fn() -> Unit) -> Int {
    let v = Tok { n: 1 };
    cb();
    discard v;
    1
}
fn main() -> Unit {
    with t = Catch { call_cu(|| -> Unit { t.throw("x") }); () }
}
