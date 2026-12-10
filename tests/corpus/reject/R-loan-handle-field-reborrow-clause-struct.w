// corpus.md §5.S.2 R-loan-handle-field-reborrow-clause-struct ❌ R-Loan: in a clause, a reborrow `x = &*self.s.r` through the `&mut n` a struct in a field of the handler's state holds, read after `*self.s.r = 5` (hole, decision 7211)
// R-frozen-state-held-mut-reborrow one field deeper. The write landed on no storage before decision 7211, so the reborrow's loan, of `*self`, survived it; it lands in `*self` now (`borrow_target`, `self_field_path`). Unchecked, frozen-referent fires at `*x`.
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
struct In: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut s: In) for Poke { tail poke() { let x = &*self.s.r; *self.s.r = 5; *x } }
fn main() -> Int { let n = 0; with c = HP(In { r: &mut n }) { c.poke() } }
