// corpus.md §5.S.2 R-loan-state-frozen-field-handle-callee-shared ❌ W-Type: R-loan-state-frozen-field-handle-callee under a `shared` receiver (hole, decision 7369)
// The receiver does not change the report: W-Type rejects the copy `(*self.h).r` handed to `mzs1` (W-Type clause 15); R-Loan's line, the write past the handle ending the instance's shared loan, was deleted with decision 7770.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke shared {
    tail poke() {
        mzs1((*self.h).r, 5);
        *(*self.h).r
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
