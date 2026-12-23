// corpus.md §5.W.16 A-const-borrow-held-reborrow ✅ W-Const clause 7: a reborrow `&*h.a` of a static's borrow a struct holds has no origins, so the struct is written while the reborrow lives (decision 16000)
// `r` is taken through `h.a`, `h` is written, and `r` is read after. Value: 1 + 1 (`h.b.n` is `r`'s) = 2.
// --- shared setup ---
struct P: forget copy { n: Int, m: Int }
struct H: forget copy { a: &P, b: &P }
const C: P = P { n: 1, m: 2 };
// --- case ---
//~ OUTCOME value 2
fn main() -> Int {
    let h = H { a: &C, b: &C };
    let r = &*h.a;
    h.b = &*r;
    (*h.b).n +% (*r).n
}
