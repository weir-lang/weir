// corpus.md §5.S.2 R-handle-mut-loan-handle-rc-holder-write-read-holder ❌ W-Type: R-loan-handle-rc-holder-write's former neighbour, the write through `w = &b` and the read through `b`, `w` not used after, which nothing observes: rejected all the same
// Formerly A-loan-handle-rc-holder-write-read-holder, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @9
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let w = &b;
    *(*w).r = 5;
    let x = *b.r;
    destroy b;
    x
}
