// corpus.md §5.S.2 R-handle-mut-loan-received-fn-byval-rc-read-first ❌ W-Type, R-Spawn: R-loan-received-fn-byval-rc's former neighbour, the read through `x.h` made before the write (decision 7130), which nothing observes: rejected all the same
// Formerly A-loan-received-fn-byval-rc-read-first, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @9
//~ ERROR R-Spawn @15
struct S2: forget { r: &mut Int }
struct S: forget { h: &Rc[heap] S2 }
fn f(x: S) -> Int {
    let k = *(*x.h).r;
    *(*x.h).r = 5;
    k
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = f(S { h: &b });
    destroy b;
    v
}
