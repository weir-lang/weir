// corpus.md §5.S.2 A-loan-state-frozen-field-borrow-beside-mut ✅ value 0: in a clause, a shared borrow `&*self.h` of what a state field not declared `mut` borrows, a struct holding an `&mut`, taken while an `&mut` of another field's referent is live, then both used (found by mutation: `held_mut_target`'s field walk, decision 7335)
// `held_mut_target` walks `*self.h` down to its field `self.h`, whose shared borrow is never re-pointed (`borrow_target`, `frozen_field`): no write through an `&mut` below it lands in storage a loan lends, so `&*self.h` takes no loan behind it and ends nothing. Taking it as a borrow of `*self` at an unknown path ended `m` (R-Loan clause 14) though `m` points elsewhere.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &S2, mut p: &mut Int) for Poke {
    tail poke() {
        let m = &mut *self.p;
        let y = &*self.h;
        *m = 4;
        *(*y).r
    }
}
fn main() -> Int {
    let n = 0;
    let k = 0;
    let s = S2 { r: &mut n };
    with c = HP(&s, &mut k) { c.poke() }
}
