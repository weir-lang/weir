// corpus.md §5.S.2 R-handle-mut-loan-received-dyn-byval-rc-write-only ❌ W-Type: R-loan-received-dyn-byval-rc's former neighbour, no read through `x.h` after the write (decision 7130), which nothing observes: rejected all the same
// Formerly A-loan-received-dyn-byval-rc-write-only, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
struct S: forget { h: &Rc[heap] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let d = dyn[al] |x: S| -> Int {
        *(*x.h).r = 5;
        0
    };
    let v = d(S { h: &b });
    destroy[al] d;
    destroy b;
    v +% n
}
