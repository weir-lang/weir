// corpus.md §5.S.2 R-handle-mut-loan-handle-rc-other ❌ W-Type: R-loan-handle-rc-write's former neighbour, the shared borrow of other storage `k` live across the write through the `&mut n` stored in the `Rc`, which nothing observes: rejected all the same
// Formerly A-loan-handle-rc-other, value 7, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 1;
    let k = 2;
    let b = rc[al](S2 { r: &mut n });
    let w = &k;
    *b.r = 5;
    let x = *w;
    destroy b;
    x +% n
}
