// corpus.md §5.K R-store-cap-state-lent-behind-generic ❌ R-Escape: R-store-cap-state-lent-behind-ref through a generic effect at `T = &Int`: `Rd<&Int>.peek` hands out `&&Int`, a borrow of `S`'s field.
// What a supplied lending capability's fields borrow is handed to every lent position, typed there, whatever the effect's type arguments (R-Store clause 15; decision 15465).
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Rd<T> { tail op peek() -> &T; }
handler S(p: &Int) for Rd<&Int> { tail peek() { &self.p } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd<&Int>, e: E]() -> Int { let pp = rd.peek(); put[e](*pp); 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { let w = 2; with s = S(&w) { f[s, h]() }; 0 };
    *r
}
