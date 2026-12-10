// corpus.md §5.S.2 A-frozen-state-held-mut-reborrow-written-before ✅ value 5: R-frozen-state-held-mut-reborrow's neighbour, the write through `*self.r` before the reborrow
// `s` freezes `n` from its making (decision 7105), after the write: `*s` reads 5.
//~ OUTCOME value 5
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke { tail poke() { *self.r = 5; let s = &*self.r; *s } }
fn main() -> Int { let n = 1; with c = HP(&mut n) { c.poke() } }
