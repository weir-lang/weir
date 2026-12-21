// corpus.md §5.K R-store-cap-state-caller-bumps ❌ R-Escape, R-Loan: N4 with the write in the caller: `f` stores a loan of `rd`'s state where `e` lends (`r`), returns; `main` bumps `s` and reads `*r`.
// A design-review repro of kernel T′ (round r15433, spikes/r15433-reviews/DesignReview/p/c03_n4_caller_bumps.w), accepted at 9510db296; closed by holder positions (R-Store clauses 14, 15).
//~ ERROR R-Escape @17
//~ ERROR R-Loan @17
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler S(k: Int, mut n: Int) for Rd { tail peek() { &self.k } tail bump() { self.n = self.n +% 1 } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd, e: E]() -> Int { let p = rd.peek(); put[e](p); 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with s = S(2, 1) { with h = H[fr](new[al] (&mut r)) { f[s, h]() }; s.bump(); *r }
}
