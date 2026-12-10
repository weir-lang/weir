// corpus.md §5.L.4 A-self-store-int-state-helper ✅ R-self-store-mut-state-helper's neighbour: the helper takes `&mut self.n` of an `Int` field beside a borrow of a clause local
// Handler storage is typed at the call by the argument's pointee, `Int`, which holds no borrow, so nothing lands in it (R-Store clause 5, decision 664), as with an allocator's `bump_alloc(…, &mut self.used, l)`. Value 5.
//~ OUTCOME value 5
fn setn(n: &mut Int, x: &Int) -> Unit { *n = *x }
effect Stash { tail op stash() -> Unit; tail op get() -> Int; }
handler H(mut n: Int) for Stash {
    tail stash() { let y = 5; setn(&mut self.n, &y) }
    tail get() { self.n }
}
fn main() -> Int {
    with h = H(0) { h.stash(); h.get() }
}
//| fn setn(n: &mut Int, x: &Int) { *n = *x }
//| effect Stash { fn stash() -> Unit; fn get() -> Int; }
//| handler H(mut n: Int) for Stash {
//|     fn stash() { let y = 5; setn(&mut self.n, &y) }
//|     fn get() { self.n }
//| }
//| fn main() -> Int {
//|     with H(0) { stash(); get() }
//| }
