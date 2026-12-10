// corpus.md §5.S.2 R-handle-mut-loan-received-finally-state-rc-read-first ❌ W-Type: R-loan-received-finally-state-rc's former neighbour, the read through `self.h` made before the write (decision 7130), which nothing observes: rejected all the same
// Formerly A-loan-received-finally-state-rc-read-first, value 5, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @10
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke {
    tail poke() { 0 }
    finally {
        let z = *(*self.h).r;
        *(*self.h).r = 5;
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { 0 };
    destroy b;
    n
}
