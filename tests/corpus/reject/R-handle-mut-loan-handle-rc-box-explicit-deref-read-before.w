// corpus.md §5.S.2 R-handle-mut-loan-handle-rc-box-explicit-deref-read-before ❌ W-Type: R-loan-handle-rc-box-explicit-deref-write's former neighbour, the read through `w` before the write, which nothing observes: rejected all the same
// Formerly A-loan-handle-rc-box-explicit-deref-read-before, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
fn main[al: Alloc, f: Free]() -> Int {
    let n = 0;
    let b = rc[al](new[al] S2 { r: &mut n });
    let w = &b;
    let x = *(***w).r;
    *(***w).r = 5;
    destroy[f] b;
    x
}
