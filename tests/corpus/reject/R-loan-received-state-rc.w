// corpus.md §5.S.2 R-loan-received-state-rc ❌ W-Type: a clause writes through the `&mut` an `Rc` reached by its handler's `mut h: &Rc[heap] S2` holds, then reads it through `self.h` (hole 7134: G8)
// W-Type rejects the write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read: handler code receives its state's fields as glue does (`receive_self`), `self.h` a loan held from outside, which the write ended. Unchecked, frozen-referent reports the read. Witness: spikes/r7100-entry/l-state-rc-mut.w (cell G8, spikes/r7100-entry/entry-audit.md).
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke {
    tail poke() {
        *(*self.h).r = 5;
        *(*self.h).r
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
//| struct S2: forget { r: &mut Int }
//| effect Poke {
//|     fn poke() -> Int;
//| }
//| handler HP(mut h: &Rc<S2>) for Poke {
//|     fn poke() {
//|         *self.h.r = 5;
//|         *self.h.r
//|     }
//| }
//| fn main() -> Int with Alloc {
//|     let n = 0;
//|     let b = rc(S2 { r: &mut n });
//|     with HP(&b) { poke() }
//| }
