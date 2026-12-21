// corpus.md §5.K R-store-cap-state-lent-option ❌ R-Escape, R-Loan: c06 with `peek` handing its state out inside an `Option`.
// A supplied capability whose op hands out a borrow of its state nested in a value lands that state where another capability lends, where the position's type can hold it (R-Store clause 15; decision 15464).
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ ERROR R-Loan @18
//~ UNCHECKED violation object-liveness
// --- shared setup ---
effect Rd { tail op peek() -> Option<&Int>; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd { tail peek() { Some<&Int>(&self.k) } tail bump() { self.n = self.n +% 1 } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd, e: E]() -> Int { match rd.peek() { Some(p) => { put[e](p); 0 }, None => 0 } }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { with s = S(2, 1) { f[s, h]() }; let w = 4; 0 };
    *r
}
