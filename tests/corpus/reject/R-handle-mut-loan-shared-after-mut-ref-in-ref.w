// corpus.md §5.S.4 R-handle-mut-loan-shared-after-mut-ref-in-ref ❌ W-Type: R-loan-shared-ends-mut-ref-in-ref's former neighbour, the shared borrow taken after the `&mut`'s last use (decision 7200), which nothing observes: rejected all the same
// Formerly A-loan-shared-after-mut-ref-in-ref, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @12
struct S2: forget { r: &mut Int }
struct S3: forget { c: Ref[home] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let b = alloc_ref(a, S3 { c: q });
    let w = &b;
    *(*w).c.r = 5;
    let s = &n;
    *s
}
