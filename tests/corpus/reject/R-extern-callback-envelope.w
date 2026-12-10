// corpus.md §5.K.10 R-extern-callback-envelope ❌ R-Envelope

// `call_cu(3, |a: Int| -> Int { q(); a })` with linear `v` live: the closure's call of `q` runs inside the extern call, so `q`'s envelope excludes A there (linear monitor). The closure passed to `call_cu` calls `q` while `v` is live and unguarded, so `q`'s envelope excludes A; the callback given for `q` throws (R-Envelope).
//~ ERROR R-Envelope @14
//~ UNCHECKED violation linear
extern "C-unwind" fn call_cu(n: Int, cb: fn(Int) -> Int) -> Int { cb(n) }
struct Tok: linear { n: Int }
fn h(q: fn() -> Unit) -> Int {
    let v = Tok { n: 1 };
    let r = call_cu(3, |a: Int| -> Int { q(); a });
    discard v;
    r
}
fn main[t: Throw]() -> Int { h(|| -> Unit { t.throw("e") }) }
