// corpus.md §5.K R-store-cap-state-lent-declared-self ❌ R-Escape, R-Loan: R-store-cap-state-caller-bumps with `peek` declaring `-> &{self} Int`: `f` stores a borrow of `S`'s state where `E` lends, and `s.bump()` runs before `*r`.
// An op whose declared result borrows its state but no Δ_inst instance lends that state (`lent_referents`, R-Store clause 15; decisions 15464, 15466).
//~ ERROR R-Escape @17
//~ ERROR R-Loan @17
//~ UNCHECKED violation receiver-loan
// --- shared setup ---
effect Rd { tail op peek() -> &{self} Int; tail op bump() -> Unit; }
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
