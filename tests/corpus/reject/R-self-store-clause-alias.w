// corpus.md §5.L.4 R-self-store-clause-alias ❌ R-Store: a clause stores a borrow of its local through a local copy of `self.h`
// `w = self.h` points where the field does, so `w.r = &y` lands in `hold`, which outlives the clause (R-Store clause 6, decision 664); `self.h.r = &y` itself is clause 2's. Borrow-liveness monitor.
//~ ERROR R-Store @7
//~ UNCHECKED violation borrow-liveness
struct Holder: forget { r: &Int }
effect Stash { tail op stash() -> Unit; }
handler H(h: &mut Holder) for Stash { tail stash() { let y = 5; let w = self.h; w.r = &y } }
fn main() -> Int {
    let zero = 0;
    let hold = Holder { r: &zero };
    with h = H(&mut hold) { h.stash() };
    *hold.r
}
//| struct Holder { r: &Int }
//| effect Stash { fn stash() -> Unit; }
//| handler H(h: &mut Holder) for Stash {
//|     fn stash() { let y = 5; let w = self.h; w.r = &y }
//| }
//| fn main() -> Int {
//|     let zero = 0;
//|     let hold = Holder { r: &zero };
//|     with H(&mut hold) { stash() };
//|     *hold.r
//| }
