// corpus.md §5.S.4 A-loan-mut-of-holder-borrow-after ✅ value 6: R-loan-mut-of-holder-handed's rewrite, the borrow through `w` taken after the call that `&mut w` was handed to (decision 13710)
// No loan through `w`'s `&mut` is live where `&mut w` is taken, so it ends none, and `p` is taken through `w` once `take` returns. Rust accepts it.
//~ OUTCOME value 6
struct Pt: forget copy { x: Int, y: Int }
struct K: forget { w: &mut &mut Pt, p: &Int }
fn take(k: K) -> Int { (**k.w).x = 5; *k.p }
fn main() -> Int {
    let o = Pt { x: 41, y: 0 };
    let z = 1;
    let w = &mut o;
    let a = take(K { w: &mut w, p: &z });
    let p = &(*w).x;
    a +% *p
}
