// corpus.md §5.S.4 A-loan-release-sees-no-borrow-forget ✅ value 5: a `forget` struct holding `&mut n`, and one whose only glue (`D`'s) holds no borrow, destroyed after a shared borrow of `n` taken past the `&mut`'s last use (R-Loan clause 1; decision 7203)
// Only glue that can see a borrow the value holds uses it: `D`'s `drop` body sees `self.k` alone. R-loan-release-glue-uses-borrow-nested is the neighbour whose inner glue holds the `&mut`.
//~ OUTCOME value 5
struct H: forget { r: &mut Int }
struct D: destruct { k: Int } drop { () }
struct G: destruct { r: &mut Int, d: D }
fn main() -> Int {
    let n = 0;
    let h = H { r: &mut n };
    *h.r = 5;
    let w = &n;
    let t = *w;
    destroy h;
    let m = 0;
    let g = G { r: &mut m, d: D { k: 1 } };
    let v = &m;
    destroy g;
    t +% *v
}
