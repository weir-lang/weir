// corpus.md §5.K R-store-cap-state-inst-state-borrow ❌ R-Bound: R-store-cap-state-outer-state-borrow in a clause of handler `G`, `rd` its Δ_inst capability: the clause stores a borrow of `rd`'s state where `h` lends, then enters `rd.bump()` and reads `*r`
// A Δ_inst capability's state is kept by what a call lands where a supplied capability lends, as a capability parameter's is (`write_back_owned`'s capability stage; decision 15320), so `G` needs `rd: shared`. Receiver-loan monitor.
//~ ERROR R-Bound @23
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
effect Run { tail op run() -> Int; }
handler G[rd: Rd, al: Alloc, fr: Free] for Run {
    tail run() {
        let z = 1;
        let r = &z;
        with h = H[fr](new[al] (&mut r)) { put[h](rd.peek()) };
        rd.bump();
        *r
    }
}
fn main[al: Alloc, fr: Free]() -> Int {
    with s = S(2, 1) { with g = G[s, al, fr] { g.run() } }
}
