// corpus.md §5.S.2 R-loan-state-handed-writer-borrow ❌ W-Type, R-Spawn: R-loan-state-handed-writer handing `&self.h`, a borrow of the field, to a callee taking `& &Rc[heap] S2` (hole 7374)
// W-Type rejects `fw`'s write, an `&mut` reached through the handle being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read of `s`: the borrow points at the state `self`, which in a clause holds only its loan of `*self` (decision 1460), so a write through what its field holds landed below `*self` (`held_in`). Unchecked, frozen-referent fires at the read.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn fw(y: & &Rc[heap] S2) -> Unit { *(**y).r = 5 }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        let s = &*(*self.h).r;
        fw(&self.h);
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
