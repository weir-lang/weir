// corpus.md §5.S.4 R-handle-mut-loan-shared-reborrow-rc-mut-rc ❌ W-Type: R-loan-shared-ends-mut-rc-mut-rc's former neighbour, the shared borrow a reborrow through the `&mut`, read before the write (decision 7200), which nothing observes: rejected all the same
// Formerly A-loan-shared-reborrow-rc-mut-rc, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @12
struct S2: forget { r: &mut Int }
struct S4: forget { m: &mut Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let inner = rc[al](S2 { r: &mut n });
    let b = rc[al](S4 { m: &mut inner });
    let w = &b;
    let x = *(*(*w).m).r;
    *(*(*w).m).r = 5;
    destroy b;
    destroy inner;
    x
}
