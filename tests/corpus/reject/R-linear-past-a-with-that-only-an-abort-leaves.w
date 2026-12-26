// corpus.md §5.K.207 R-linear-past-a-with-that-only-an-abort-leaves ❌ R-Linear: the body of the `with` does not end, and its clause answers for it, so the code goes on past it with `q`
// Found by the fuzzer, beside the self-hosted check, which took what follows such a `with` as not reached.
//~ ERROR R-Linear @9
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { 0 } }
struct P: linear { a: Int }
fn fail[t: Throw]() -> ! { t.throw("x") }
fn main() -> Int {
    let q = P { a: 1 };
    with t = Catch { fail[t]() }
}
