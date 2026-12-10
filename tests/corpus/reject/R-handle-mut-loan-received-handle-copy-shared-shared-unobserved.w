// corpus.md §5.S.2 R-handle-mut-loan-received-handle-copy-shared-shared-unobserved ❌ W-Type: R-loan-received-handle-copy-shared-shared's former neighbour, the copy written and nothing read through the parameter after, which nothing observes: rejected all the same
// Formerly A-loan-received-handle-copy-shared-shared-unobserved, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
struct S2: forget { r: &mut Int }
fn f(x: & &Rc[heap] S2) -> Int {
    let q = (**x).r;
    *q = 5;
    0
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&rb);
    destroy b;
    v +% n
}
