// corpus.md §5.K.184 A-store-shared-holder-deref ✅ value 3: `*p = s` through `p = &mut t`, `t` a shared borrow of `c.n`, lands in `t` alone, so `&mut c` meets no live loan (decision 12625)
// The store lands where `p` points and past it only where a write through `t` would (`store_reach`, R-Store clause 1): `t` is a shared borrow, whose referent is frozen (W-Type clause 15), so `c` gains nothing, though `p`'s origins name it. Before decision 12625 the store went on to all `p` reaches: `c` gained the loan `&c.n` of itself, and `q.n = 3` ended it with `c` still live (R-Loan).
//~ OUTCOME value 3
struct C: forget { p: &Int, n: Int }
fn main() -> Int {
    let a = 1;
    let c = C { p: &a, n: 2 };
    let s = &c.n;
    let t = s;
    let p = &mut t;
    *p = s;
    let q = &mut c;
    q.n = 3;
    c.n
}
