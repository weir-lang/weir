// corpus.md §5.S.2 A-loan-state-call-writes-behind-mut-read-first ✅ value 6: R-loan-state-call-writes-behind-mut's neighbour, the reborrow read before the call writes behind the state field's `&mut` (decision 7334)
// `x`'s loan is dead when `wr` ends it; the clause reads the written value through `self.p` after.
//~ OUTCOME value 6
struct In: forget { r: &mut Int }
fn wr(i: &mut In) -> Unit { *(*i).r = 5 }
effect Poke { tail op poke() -> Int; }
handler HP(mut p: &mut In) for Poke { tail poke() { let x = &*(*self.p).r; let v = *x; wr(&mut *self.p); v +% *(*self.p).r } }
fn main() -> Int { let n = 1; let i = In { r: &mut n }; with c = HP(&mut i) { c.poke() } }
