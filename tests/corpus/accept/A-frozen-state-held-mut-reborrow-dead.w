// corpus.md §5.S.2 A-frozen-state-held-mut-reborrow-dead ✅ value 6: R-frozen-state-held-mut-reborrow's neighbour, the reborrow's last use before the write
// `s` is read before `*self.r = 5` and not after it; the later `*self.r` is no use of `s` (decision 7105).
//~ OUTCOME value 6
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut Int) for Poke { tail poke() { let s = &*self.r; let x = *s; *self.r = 5; x +% *self.r } }
fn main() -> Int { let n = 1; with c = HP(&mut n) { c.poke() } }
