// corpus.md §5.L.4 R-self-store-clause-generic ❌ R-Store: a clause stores a borrow of its local into `self.h.r` through a generic helper
// `store<&Int>(&mut self.h.r, &y)` replaces what `hold.r` holds with `&y`: the storage lies behind the handler's field, typed `&Int` at the call by the argument's pointee, and outlives the clause (R-Store clause 6, decision 664). Borrow-liveness monitor.
//~ ERROR R-Store @8
//~ UNCHECKED violation borrow-liveness
fn store<T>(slot: &mut T, x: T) -> Unit { let old = replace(slot, x); destroy old; }
struct Holder: forget { r: &Int }
effect Stash { tail op stash() -> Unit; }
handler H(mut h: &mut Holder) for Stash { tail stash() { let y = 5; store<&Int>(&mut self.h.r, &y) } }
fn main() -> Int {
    let zero = 0;
    let hold = Holder { r: &zero };
    with h = H(&mut hold) { h.stash() };
    *hold.r
}
//| fn store<T>(slot: &mut T, x: T) { let old = replace(slot, x); }
//| struct Holder { r: &Int }
//| effect Stash { fn stash() -> Unit; }
//| handler H(mut h: &mut Holder) for Stash {
//|     fn stash() { let y = 5; store(&mut self.h.r, &y) }
//| }
//| fn main() -> Int {
//|     let zero = 0;
//|     let hold = Holder { r: &zero };
//|     with H(&mut hold) { stash() };
//|     *hold.r
//| }
