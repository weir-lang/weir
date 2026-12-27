// corpus.md §5.K.208 A-closure-call-writes-beside-a-borrow ✅ R-Loan: a closure called by name writes `w.p.x` while a shared borrow, then an exclusive one, of `w.p.y` is live (value 6)
// A call by name ends what its body's writes end, at their places (W-ClosureBorrow clause 4, R-Loan clause 2). The call's own checks ended every loan of `w` first.
//~ OUTCOME value 6
struct P: forget { x: Int, y: Int }
struct W: forget { p: P }
fn main() -> Int {
    let w = W { p: P { x: 1, y: 2 } };
    let c = || -> Unit { w.p.x = 3 };
    let r = &w.p.y;
    c();
    let v = *r;
    let m = &mut w.p.y;
    c();
    *m = 4;
    v +% w.p.y
}
