// corpus.md §5.S.2 R-handle-mut-loan-state-handed-writer-ref-read-first ❌ W-Type, R-Spawn: R-loan-state-handed-writer-ref's former neighbour, the borrow read before the callee writes (decision 7374), which nothing observes: rejected all the same
// Formerly A-loan-state-handed-writer-ref-read-first, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
//~ ERROR R-Spawn @12
struct S2: forget { r: &mut Int }
fn fw(y: &Ref[_] S2) -> Unit { *(*y).r = 5 }
effect Poke { tail op poke() -> Int; }
handler HP<r: region>(h: &Ref[r] S2) for Poke {
    tail poke() {
        let s = &*(*self.h).r;
        let t = *s;
        fw(self.h);
        t
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let ar = arena[al]();
    let b = alloc_ref(ar, S2 { r: &mut n });
    with c = HP(&b) { c.poke() }
}
