// corpus.md §5.S.4 R-handle-mut-loan-shared-after-mut-rc-in-rc-read-n ❌ W-Type: R-loan-shared-ends-mut-rc-in-rc-read-n's former neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200), which nothing observes: rejected all the same
// Formerly A-loan-shared-after-mut-rc-in-rc-read-n, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
struct S3: destruct { c: Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S3 { c: rc[al](S2 { r: &mut n }) });
    let w = &b;
    *(*(*w).c).r = 5;
    destroy b;
    let s = &n;
    *s
}
