// corpus.md §5.K.197 R-handle-mut-loan-handle-ref-holder-free-mut-write ❌ W-Type: R-model-frozen-ref-holder-write's former neighbour, the cell's `&mut` made past another cell's handle, written and read through `w = &q`, which nothing observes: rejected all the same
// Formerly A-loan-handle-ref-holder-free-mut-write, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) no `&mut` is made into storage an `Rc` or `Ref` reaches (K2); that storage is written by assignment or a built-in; a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
//~ ERROR W-Type @12
struct S2: forget { r: &mut Int }
struct C: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, C { n: 0 });
    let q = alloc_ref(a, S2 { r: &mut c.n });
    let w = &q;
    *(*w).r = 5;
    *(*w).r
}
