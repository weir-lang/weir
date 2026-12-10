// corpus.md §5.S.2 R-handle-mut-loan-received-state-field-int-read ❌ W-Type: R-loan-received-state-field-copy's former neighbour reading an `Int` field before the write (decision 7264), which nothing observes: rejected all the same
// Formerly A-loan-received-state-field-int-read, value 3, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @8
struct S2: forget { r: &mut Int }
struct SR: forget { h: &Rc[heap] S2, c: Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: SR) for Poke {
    tail poke() { let k = self.h.c; *(*self.h.h).r = 5; k }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = with hc = HP(SR { h: &b, c: 3 }) { hc.poke() };
    destroy b;
    v
}
