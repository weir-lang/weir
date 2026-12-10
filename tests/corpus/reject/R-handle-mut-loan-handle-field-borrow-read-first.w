// corpus.md §5.S.2 R-handle-mut-loan-handle-field-borrow-read-first ❌ W-Type: R-loan-handle-field-borrow-rc's former neighbour: `y = &(*q).r` read before the write through the payload's `&mut n`, which nothing observes: rejected all the same
// Formerly A-loan-handle-field-borrow-read-first, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S2 { r: &mut n });
    let y = &(*q).r;
    let x = **y;
    *(*q).r = 5;
    destroy q;
    x +% n
}
