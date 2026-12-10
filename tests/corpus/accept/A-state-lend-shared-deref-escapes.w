// corpus.md §5.S.2 A-state-lend-shared-deref-escapes ✅ value 1: a handler holding `r: &Int` returns `&*self.r`, which leaves the `with` past another clause
// A reborrow past a shared `&` keeps the target's origins (decision 7805): nothing writes through the state there (W-Type clause 15). The rewrite of a read-only handler over `&mut` state.
//~ OUTCOME value 1
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HR(mut r: &Int, mut v: Bool) for Pk2 { tail peek() { &*self.r } tail poke() { self.v = true } }
fn main() -> Int { let n = 1; let p = with c = HR(&n, false) { let p = c.peek(); c.poke(); p }; *p }
