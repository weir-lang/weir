// corpus.md §5.S.2 A-state-lend-mut-of-shared-escapes ✅ value 1: a handler holding `r: &mut &Int` returns `&**self.r`, which leaves the `with`
// The path passes an `&` below the `&mut`: the reborrow keeps the target's origins (decision 7805), not the state.
//~ OUTCOME value 1
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HR(mut r: &mut &Int, mut v: Bool) for Pk2 { tail peek() { &**self.r } tail poke() { self.v = true } }
fn main() -> Int { let n = 1; let q = &n; let p = with c = HR(&mut q, false) { let p = c.peek(); c.poke(); p }; *p }
