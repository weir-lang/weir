// corpus.md §5.S.2 R-handle-mut-loan-glue-handed-writer-read-first ❌ W-Type, R-Spawn: R-loan-glue-handed-writer's former neighbour, the borrow read before the callee writes (decision 7374), which nothing observes: rejected all the same
// Formerly A-loan-glue-handed-writer-read-first, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
//~ ERROR R-Spawn @10
struct S2: forget { r: &mut Int }
fn fw(y: &Rc[heap] S2) -> Unit { *(*y).r = 5 }
struct SG: destruct { h: &Rc[heap] S2 } drop {
    let s = &*(*self.h).r;
    let z = *s;
    fw(self.h);
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let sg = SG { h: &b };
    destroy sg;
    destroy b;
    n
}
