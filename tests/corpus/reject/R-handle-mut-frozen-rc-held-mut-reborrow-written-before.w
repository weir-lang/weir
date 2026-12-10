// corpus.md §5.S.2 R-handle-mut-frozen-rc-held-mut-reborrow-written-before ❌ W-Type: R-frozen-rc-held-mut-reborrow's former neighbour, the write through the `Rc`'s `&mut n` made before the reborrow, which nothing observes: rejected all the same
// Formerly A-frozen-rc-held-mut-reborrow-written-before, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @8
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    *(*q).r = 5;
    let s = &*(*q).r;
    let x = *s;
    destroy q;
    x
}
