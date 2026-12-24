// corpus.md §5.K.34 A-closure-repoint-in-body ✅ W-ClosureBorrow clause 8: the body itself re-points through an `&mut &mut Int`
// The write to `*pr` lands on the `&mut` `r` is, not on `b`, so the `&mut b` it stores is live.
//~ OUTCOME value 2
fn main() -> Int {
    let a = 1; let b = 2;
    let r = &mut a;
    let pr = &mut r;
    let g = || -> Unit { *pr = &mut b; };
    g();
    *r
}
