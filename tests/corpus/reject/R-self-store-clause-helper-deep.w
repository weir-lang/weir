// corpus.md §5.L.4 R-self-store-clause-helper-deep ❌ R-Store: a clause hands `self.h` and a borrow of its local to a helper that stores it two calls deep
// `set2` passes both on to `set`, which stores `&y` into `hold`, the storage `self.h` points to: it outlives the clause, so the store is R-Store at the clause's call (clause 6, decision 664), as R-store-param-through-helper is in a function. Borrow-liveness monitor.
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
struct Holder: forget { r: &Int }
fn set(h: &mut Holder, x: &Int) -> Unit { h.r = x }
fn set2(h: &mut Holder, x: &Int) -> Unit { set(h, x) }
effect Stash { tail op stash() -> Unit; }
handler H(h: &mut Holder) for Stash { tail stash() { let y = 5; set2(self.h, &y) } }
fn main() -> Int {
    let zero = 0;
    let hold = Holder { r: &zero };
    with h = H(&mut hold) { h.stash() };
    *hold.r
}
//| struct Holder { r: &Int }
//| fn set(h: &mut Holder, x: &Int) { h.r = x }
//| fn set2(h: &mut Holder, x: &Int) { set(h, x) }
//| effect Stash { fn stash() -> Unit; }
//| handler H(h: &mut Holder) for Stash {
//|     fn stash() { let y = 5; set2(self.h, &y) }
//| }
//| fn main() -> Int {
//|     let zero = 0;
//|     let hold = Holder { r: &zero };
//|     with H(&mut hold) { stash() };
//|     *hold.r
//| }
