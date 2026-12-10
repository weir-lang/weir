// corpus.md §5.S.2 R-handle-mut-frozen-rc-held-mut-reborrow-dead ❌ W-Type: R-frozen-rc-held-mut-reborrow's former neighbour, the reborrow's last use before the write, which nothing observes: rejected all the same
// Formerly A-frozen-rc-held-mut-reborrow-dead, value 6, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 1;
    let q = rc[al](S2 { r: &mut n });
    let s = &*(*q).r;
    let x = *s;
    *(*q).r = 5;
    let y = x +% *(*q).r;
    destroy q;
    y
}
