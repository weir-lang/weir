// corpus.md §5.S.2 R-handle-mut-frozen-rc-reborrowed-mut-dead ❌ W-Type: R-frozen-rc-reborrowed-mut-in-rc's former neighbour, `w`'s last use before the write, which nothing observes: rejected all the same
// Formerly A-frozen-rc-reborrowed-mut-dead, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1); no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in, whether or not anything uses the target afterwards.
//~ ERROR W-Type @9
//~ ERROR W-Type @12
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let b = rc[al](S2 { r: &mut *(*q).r });
    let w = &b;
    let x = *(*w).r;
    *(*b).r = 5;
    let y = x +% *(*b).r;
    destroy b;
    destroy q;
    y
}
