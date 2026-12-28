// corpus.md §5.K R-store-by-a-relay-installed-here ❌ R-Store: `put` stores `&y` where `w` lends, and `w` lends on what `e` does, which this code was given
//~ ERROR R-Store @9
//~ UNCHECKED violation borrow-liveness
effect E { tail op get() -> &mut &Int; tail op rd() -> Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } tail rd() { ***self.k } finally { let b = self.k; destroy b } }
handler W[e: E] for E { tail get() { e.get() } tail rd() { e.rd() } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[e: E]() -> Int { { let y = 5; with w = W[e] { put[w](&y) } }; e.rd() }
fn main[al: Alloc, fr: Free]() -> Int { let z = 1; let r = &z; with h = H[fr](new[al] (&mut r)) { f[h]() } }
