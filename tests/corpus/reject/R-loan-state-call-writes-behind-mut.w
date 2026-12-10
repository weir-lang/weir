// corpus.md §5.S.2 R-loan-state-call-writes-behind-mut ❌ R-Loan: in a clause, a callee writing through the `&mut` inside what a state field's `&mut` points to ends a shared reborrow of its target taken before (found by mutation: `behind_mut`'s `*self` arm, decision 7334)
// `wr(&mut *self.p)` lands in `*self`, the storage the state's borrows point to, which has no type of its own: `behind_mut` follows the stand-ins below it (`receive_self`) to the one `(*self.p).r` points to, so the call ends `x`'s loan (R-Loan clause 15, decision 5375). R-loan-call-writes-behind-mut in handler state. Unchecked, frozen-referent reports `*x`.
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
struct In: forget { r: &mut Int }
fn wr(i: &mut In) -> Unit { *(*i).r = 5 }
effect Poke { tail op poke() -> Int; }
handler HP(mut p: &mut In) for Poke { tail poke() { let x = &*(*self.p).r; wr(&mut *self.p); *x } }
fn main() -> Int { let n = 0; let i = In { r: &mut n }; with c = HP(&mut i) { c.poke() } }
