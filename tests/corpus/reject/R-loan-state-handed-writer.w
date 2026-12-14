// corpus.md §5.S.2 R-loan-state-handed-writer ❌ W-Type, R-Spawn: a tail clause borrows `&*(*self.h).r`, the target of the `&mut` an `Rc` payload reached through its state field `mut h: &Rc[heap] S2` holds, hands `self.h` to a callee that writes through it, then reads the borrow (hole 7374, a regression of the round: the pre-round base refused it)
// W-Type rejects `fw`'s write, an `&mut` reached through the handle being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read of `s`: handing `self.h` on to a possible writer ended every loan of what its handle's `&mut` points to (`handed`, `value_writes`), here the stand-in below `*self` that `s`'s loan lent; the hole was the walk stopping at `*self`, which has no type of its own (decision 1460, `holds_mut`, `held_in`). Unchecked, frozen-referent fires at the read. Witness: spikes/r7100-loan/mutate-findings/f-state-handed-writer.w.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn fw(y: &Rc[heap] S2) -> Unit { *(*y).r = 5 }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke {
    tail poke() {
        let s = &*(*self.h).r;
        fw(self.h);
        *s
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = with c = HP(&b) { c.poke() };
    destroy b;
    v
}
