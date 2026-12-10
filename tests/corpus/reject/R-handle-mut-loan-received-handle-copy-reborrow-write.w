// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-reborrow-write ❌ W-Type: an `&mut` copied out of an `&Rc[heap] S2` parameter's payload is reborrowed `&mut *q` and written through; nothing reads through the parameter after (precision regained, decision 7336), which nothing observes: rejected all the same
// Formerly A-loan-received-handle-copy-reborrow-write, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
struct S2: forget { r: &mut Int }
fn f(x: &Rc[heap] S2) -> Unit {
    let q = (*x).r;
    let m = &mut *q;
    *m = 5;
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    f(&b);
    destroy b;
    n
}
