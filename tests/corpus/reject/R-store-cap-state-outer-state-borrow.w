// corpus.md §5.K R-store-cap-state-outer-state-borrow ❌ R-Bound: `g` stores a borrow of its capability parameter `rd`'s state through `h`'s lent `&mut` into `r`, then enters `rd.bump()` and reads `*r`; `S` is not `shared`
// A call landing what it hands where a supplied capability lends keeps a borrow of a capability parameter's state (`write_back_owned`'s capability stage; R-Store clause 15, R-Loan; decision 15320), so `rd.bump()` is entered while `r` holds it and `g` needs `rd: shared`. Receiver-loan monitor.
//~ ERROR R-Bound @20
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn g[rd: Rd, al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { put[h](rd.peek()) };
    rd.bump();
    *r
}
fn main[al: Alloc, fr: Free]() -> Int {
    with s = S(2, 1) { g[s, al, fr]() }
}
