// corpus.md §5.L.4 R-self-store-clause-closure ❌ R-Store: a closure in a clause calls a helper storing a borrow of the clause's local into what `self.h` points to
// Inside the closure `*self` and `y` are captures, so the store is part of its summary (decision 435); applied where `c()` runs, it lands in `*self`, which outlives the clause (R-Store clause 6, decision 664). Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
struct Holder: forget { r: &Int }
fn set(h: &mut Holder, x: &Int) -> Unit { h.r = x }
effect Stash { tail op stash() -> Unit; }
handler H(h: &mut Holder) for Stash { tail stash() { let y = 5; let c = || -> Unit { set(self.h, &y) }; c() } }
fn main() -> Int {
    let zero = 0;
    let hold = Holder { r: &zero };
    with h = H(&mut hold) { h.stash() };
    *hold.r
}
//| struct Holder { r: &Int }
//| fn set(h: &mut Holder, x: &Int) { h.r = x }
//| effect Stash { fn stash() -> Unit; }
//| handler H(h: &mut Holder) for Stash {
//|     fn stash() { let y = 5; let c = || { set(self.h, &y) }; c() }
//| }
//| fn main() -> Int {
//|     let zero = 0;
//|     let hold = Holder { r: &zero };
//|     with H(&mut hold) { stash() };
//|     *hold.r
//| }
