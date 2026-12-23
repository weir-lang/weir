// corpus.md §5.W.16 R-const-borrow-held-reborrow-local ❌ R-Loan: beside A-const-borrow-held-reborrow, a reborrow `&*h.a` where `h.a` borrows a local holds that local's loan, which a write of the local ends (W-Const clause 7, decision 16000)
// `h.b` still holds a static's borrow, `c` is a copy of `C` that is written.
//~ ERROR R-Loan @15
//~ UNCHECKED violation frozen-referent
// --- shared setup ---
struct P: forget copy { n: Int, m: Int }
struct H: forget copy { a: &P, b: &P }
const C: P = P { n: 1, m: 2 };
// --- case ---
fn main() -> Int {
    let c = C;
    let h = H { a: &c, b: &C };
    let r = &*h.a;
    c.n = 5;
    (*r).n
}
