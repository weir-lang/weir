// corpus.md §5.S.2 R-loan-received-finally-state-rc ❌ W-Type: `finally` writes through the `&mut` an `Rc` reached by its handler's `mut h: &Rc[heap] S2` holds, then reads it through `self.h` (hole 7134: G8)
// As in R-loan-received-state-rc, from `finally`: W-Type rejects the write (W-Type clause 15), the one report; R-Loan's at the read, the write ending the loan `self.h` held, went with decision 7770. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/l-finally-rc-only.w (cell G8, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke {
    tail poke() { 0 }
    finally {
        *(*self.h).r = 5;
        let z = *(*self.h).r;
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { 0 };
    destroy b;
    n
}
