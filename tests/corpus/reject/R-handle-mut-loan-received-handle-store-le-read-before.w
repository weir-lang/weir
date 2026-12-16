// corpus.md §5.S.2 R-handle-mut-loan-received-handle-store-le-read-before ❌ W-Type: R-loan-received-handle-store-le's former neighbour, the load through the parameter before `store_le` writes through its payload's `&mut` (decision 7333), which nothing observes: rejected all the same
// Formerly A-loan-received-handle-store-le-read-before, value 7, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @7
struct V: forget { v: &mut Array[4] u8 }
fn f(w: &Rc[heap] V) -> u32 {
    let x = load_le<u32>(array_view(&*(*w).v), 0usize);
    store_le<u32>(array_view_mut((*w).v), 0usize, 7u32);
    x
}
fn main[al: Alloc]() -> u32 {
    let n = array_repeat(0u8, 4);
    let b = rc[al](V { v: &mut n });
    let x = f(&b);
    destroy b;
    x +% load_le<u32>(array_view(&n), 0usize)
}
