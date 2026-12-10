// corpus.md §5.S.2 R-handle-mut-loan-handle-field-borrow-inside ❌ W-Type: R-loan-handle-field-borrow-rc's former neighbour: the payload's `&mut` was made past another handle, `&mut (*q0).a`, which nothing observes: rejected all the same
// Formerly A-loan-handle-field-borrow-inside, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in; a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @9
//~ ERROR W-Type @11
struct A: forget { a: Int }
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let q0 = rc[al](A { a: 0 });
    let q = rc[al](S2 { r: &mut (*q0).a });
    let y = &(*q).r;
    *(*q).r = 5;
    let x = **y;
    destroy q;
    destroy q0;
    x
}
