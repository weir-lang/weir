// corpus.md §5.S.2 R-handle-mut-loan-received-glue-field-read-first ❌ W-Type: R-loan-received-glue-field-copy's former neighbour, the copy read before the write (decision 7264), which nothing observes: rejected all the same
// Formerly A-loan-received-glue-field-read-first, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @7
struct S2: forget { r: &mut Int }
struct SR: forget { h: &Rc[heap] S2 }
struct G: destruct { h: SR } drop {
    let y = self.h.h; let z = *(*y).r; *(*self.h.h).r = z +% 5;
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let s = G { h: SR { h: &b } };
    destroy s;
    destroy b;
    0
}
