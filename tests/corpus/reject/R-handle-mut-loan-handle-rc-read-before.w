// corpus.md §5.S.2 R-handle-mut-loan-handle-rc-read-before ❌ W-Type: R-loan-handle-rc-write's former neighbour, a shared reborrow through the `&mut n` stored in the `Rc`, last used before the write through it, which nothing observes: rejected all the same
// Formerly A-loan-handle-rc-read-before, value 6, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 1;
    let b = rc[al](S2 { r: &mut n });
    let w = &*b.r;
    let x = *w;
    *b.r = 5;
    destroy b;
    x +% n
}
