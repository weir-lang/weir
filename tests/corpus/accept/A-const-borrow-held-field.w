// corpus.md §5.W.16 A-const-borrow-held-field ✅ W-Const clause 7: `&h.a.n`, a field reached through a static's borrow a struct holds, has no origins, so it leaves the function `h` is a local of (decision 16000)
// `nested` goes through two structs, `whole` reborrows. Value: 1 + 2 + 2 = 5.
// --- shared setup ---
struct P: forget copy { n: Int, m: Int }
struct H: forget copy { a: &P, b: &P }
struct G: forget copy { h: H }
const C: P = P { n: 1, m: 2 };
// --- case ---
//~ OUTCOME value 5
fn field() -> &Int { let h = H { a: &C, b: &C }; &h.a.n }
fn nested() -> &Int { let g = G { h: H { a: &C, b: &C } }; &g.h.b.m }
fn whole() -> &P { let h = H { a: &C, b: &C }; &*h.b }
fn main() -> Int {
    let f = field();
    let n = nested();
    let w = whole();
    *f +% *n +% (*w).m
}
