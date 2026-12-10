// corpus.md §5.S.4 R-handle-mut-loan-shared-reborrow-rc-in-rc-replace ❌ W-Type: R-loan-shared-ends-mut-rc-in-rc-replace's former neighbour, the shared borrow a reborrow through the `&mut`, read before the write (decision 7200), which nothing observes: rejected all the same
// Formerly A-loan-shared-reborrow-rc-in-rc-replace, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @11
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let w = &b;
    let x = *(*(*w).c).r;
    replace((*(*w).c).r, 5);
    destroy b;
    x
}
