// corpus.md §5.K.47 A-loop-reborrow-disjoint-after ✅ R-Loan: after a loop, a reborrow of `*s` (taken through `r`) lends only `x.f`, so `k`'s loan of `x.g` stays live
// (kills `src/check/expr.rs:1593:40: replace < with ==` and `… with >` in `Checker<'p>::check_loop`) A loan taken before the loop keeps the loans it was taken through across the loop's undone passes. Value 11.
//~ OUTCOME value 11
struct P: forget { f: Int, g: Int }
fn main() -> Int {
    let x = P { f: 1, g: 2 };
    let r = &mut x;
    let s = &mut (*r).f;
    let y = 0;
    let z = 0;
    let w = &y;
    for i in 0..2 { w = &z; };
    let k = &mut (*r).g;
    let s2 = &mut *s;
    *s2 = 5;
    *k = 6;
    *w +% x.f +% x.g
}
