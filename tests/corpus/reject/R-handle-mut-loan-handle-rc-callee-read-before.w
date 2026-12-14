// corpus.md §5.S.2 R-handle-mut-loan-handle-rc-callee-read-before ❌ W-Type, R-Spawn: R-loan-handle-rc-callee's former neighbour, a shared reborrow of `n` through the `Rc`'s `&mut`, read before the call given `&b`, which nothing observes: rejected all the same
// Formerly A-loan-handle-rc-callee-read-before, value 6, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
//~ ERROR R-Spawn @12
struct S2: forget { r: &mut Int }
fn poke(b: &Rc[heap] S2) -> Unit { *b.r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 1;
    let b = rc[al](S2 { r: &mut n });
    let w = &*b.r;
    let x = *w;
    poke(&b);
    destroy b;
    x +% n
}
