// corpus.md §5.W.16 R-const-borrow-held-field-local ❌ R-Escape: beside A-const-borrow-held-field, `&h.a.n` where `h.a` borrows a local ends with that local, and so does a field of the struct itself, which holds statics only (W-Const clause 7, decision 16000)
// `through` reaches the local `c`; `own` borrows `h`'s own field `a`, the borrow and not what it points to.
//~ ERROR R-Escape @11
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
struct P: forget copy { n: Int, m: Int }
struct H: forget copy { a: &P, b: &P }
const C: P = P { n: 1, m: 2 };
// --- case ---
fn through() -> &Int { let c = C; let h = H { a: &c, b: &C }; &h.a.n }
fn own() -> & &P { let h = H { a: &C, b: &C }; &h.a }
fn main() -> Int {
    let t = through();
    let o = own();
    *t +% (**o).n
}
