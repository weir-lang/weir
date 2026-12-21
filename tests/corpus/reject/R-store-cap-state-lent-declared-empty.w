// corpus.md §5.K R-store-cap-state-lent-declared-empty ❌ R-Escape, R-Loan: `peek` declares `-> &{} Int` and returns `S`'s field, a borrow of main's `w`; `f` stores it where `E` lends (`r`), and `w` ends before `*r`.
// An op whose declared result borrows only what its handler's fields borrow still lends: its referents count (`lent_referents`, R-Store clause 15; decisions 15464, 15466).
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ ERROR R-Loan @18
//~ UNCHECKED violation borrow-liveness
// --- shared setup ---
effect Rd { tail op peek() -> &{} Int; }
handler S(k: &Int) for Rd { tail peek() { self.k } }
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
fn put[e: E](p: &Int) -> Unit { let q = e.get(); *q = p; () }
fn f[rd: Rd, e: E]() -> Int { let p = rd.peek(); put[e](p); 0 }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 1;
    let r = &z;
    with h = H[fr](new[al] (&mut r)) { let w = 2; with s = S(&w) { f[s, h]() }; 0 };
    *r
}
