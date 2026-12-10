// corpus.md §5.S.2 R-handle-mut-loan-state-frozen-field-handle-callee-read-first ❌ W-Type: R-loan-state-frozen-field-handle-callee's former neighbour, the payload's target read before the callee writes it (decision 7369), which nothing observes: rejected all the same
// Formerly A-loan-state-frozen-field-handle-callee-read-first, value 0, accepted by R-Loan's precision. Under decision 82 (decision 7711) copying an `&mut` out of storage reached past a handle is rejected (K1); a reader reborrows it `&*`, whether or not anything uses the target afterwards.
//~ ERROR W-Type @9
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        let v = *(*self.h).r;
        mzs1((*self.h).r, 5);
        v
    }
}
fn mzs1(h: &mut Int, x: Int) -> Unit { *h = x }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
