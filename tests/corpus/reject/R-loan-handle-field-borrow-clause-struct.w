// corpus.md §5.S.2 R-loan-handle-field-borrow-clause-struct ❌ R-Loan: in a clause, `y = &self.s` of a field holding a struct whose field holds the `&mut n`, `*self.s.r = 5`, `*(*y).r` (hole, decision 7211)
// Before decision 7211 a write through an `&mut` held below a field of `self` landed on no storage (`borrow_target` placed only a field of `self` itself in `*self`), so nothing `y` held could end. It lands in `*self` now (`self_field_path`), as `y`'s loan of what the field's `&mut`s point to does (decision 7210). Unchecked, frozen-referent fires at `*(*y).r`.
//~ ERROR R-Loan @7
//~ UNCHECKED violation frozen-referent
struct In: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(mut s: In) for Poke { tail poke() { let y = &self.s; *self.s.r = 5; *(*y).r } }
fn main() -> Int { let n = 0; with c = HP(In { r: &mut n }) { c.poke() } }
