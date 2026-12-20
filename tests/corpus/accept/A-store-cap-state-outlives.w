// corpus.md §5.K A-store-cap-state-outlives ✅ value 5: R-store-cap-state-callee with `x` declared before `r`: the borrow `put` stores where `h`'s `get` lends outlives every reader, directly and through a handler's field
// The neighbour of decision 15320: the store lands in `r`, which `x` outlives.
// --- shared setup ---
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
effect F { tail op go() -> Unit; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
handler V[e: E](b: &Int) for F { tail go() { let q = e.get(); *q = self.b; () } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let x = 5;
    let w = 4;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) {
        put[h](&w);
        with v = V[h](&x) { v.go() };
        h.rd()
    }
}
