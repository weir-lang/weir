// corpus.md §5.K.197 R-handle-mut-loan-handle-ref-callee-poke-read-holder ❌ W-Type, R-Spawn: R-model-frozen-ref-callee-poke-read's former neighbour, the caller reads through the cell `b` itself after `poke(&b)`, which nothing observes: rejected all the same
// Formerly A-loan-handle-ref-callee-poke-read-holder, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
//~ ERROR R-Spawn @11
struct S2: forget { r: &mut Int }
fn poke(h: &Ref[_] S2) -> Unit { *(*h).r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let b = alloc_ref(a, S2 { r: &mut n });
    poke(&b);
    *b.r
}
