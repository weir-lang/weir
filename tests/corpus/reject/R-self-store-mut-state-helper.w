// corpus.md §5.L.4 R-self-store-mut-state-helper ❌ R-Store: a clause stores a borrow of its local into its own `mut` field through a helper
// `setr(&mut self.r, &y)` leaves the handler's state holding `&y`, which `get` reads after `stash` returned. The state outlives the clause like what its fields borrow (R-Store clause 6, decision 664); the direct `self.r = &y` is clause 2's. Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
fn setr(slot: &mut &Int, x: &Int) -> Unit { *slot = x }
effect Stash { tail op stash() -> Unit; tail op get() -> Int; }
handler H(mut r: &Int) for Stash {
    tail stash() { let y = 5; setr(&mut self.r, &y) }
    tail get() { *self.r }
}
fn main() -> Int {
    let zero = 0;
    with h = H(&zero) { h.stash(); h.get() }
}
//| fn setr(slot: &mut &Int, x: &Int) { *slot = x }
//| effect Stash { fn stash() -> Unit; fn get() -> Int; }
//| handler H(mut r: &Int) for Stash {
//|     fn stash() { let y = 5; setr(&mut self.r, &y) }
//|     fn get() { *self.r }
//| }
//| fn main() -> Int {
//|     let zero = 0;
//|     with H(&zero) { stash(); get() }
//| }
