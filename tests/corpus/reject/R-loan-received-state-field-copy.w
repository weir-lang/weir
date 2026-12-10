// corpus.md §5.S.2 R-loan-received-state-field-copy ❌ W-Type: a clause copies the `&Rc[heap] S2` a by-value state field holds, writes through the `&mut` the `Rc` holds, then reads through the copy (decision 7264)
// W-Type rejects the write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted the route, R-Loan also reported the read through `y`: `self` held the loan of what its fields borrow, `y`, read out of `self`, held it too, and the write ended it. Unchecked, frozen-referent reports the read of `y`.
//~ ERROR W-Type @9
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct SR: forget { h: &Rc[heap] S2 }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: SR) for Poke {
    tail poke() { let y = self.h.h; *(*self.h.h).r = 5; *(*y).r }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = with hc = HP(SR { h: &b }) { hc.poke() };
    destroy b;
    v
}
