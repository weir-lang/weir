// corpus.md §5.S.2 R-handle-mut-frozen-rc-reborrowed-mut-handle-written ❌ W-Type: R-frozen-rc-reborrowed-mut-in-rc's former neighbour, another field of the holder's payload written under `w = &b`, which nothing observes: rejected all the same
// Formerly A-frozen-rc-reborrowed-mut-handle-written, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1); no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in, whether or not anything uses the target afterwards.
//~ ERROR W-Type @8
struct S2: forget { a: Int, r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { a: 0, r: &mut n });
    let b = rc[al](S2 { a: 0, r: &mut *(*q).r });
    let w = &b;
    (*b).a = 5;
    let x = *(*w).r +% (*(*w)).a;
    destroy b;
    destroy q;
    x
}
