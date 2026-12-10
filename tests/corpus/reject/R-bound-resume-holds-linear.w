// corpus.md §5.P.2 R-bound-resume-holds-linear ❌ R-Bound

// As A-bound-resume-no-reentry, with the body `h.a(); t.throw("x")` under an outer `Catch`: the body aborts past the `with`, outside `H`'s resume envelope (R-Bound at the `with`, with a note at the clause line that forced the envelope). Unchecked, the throw unwinds the clause frame and drops `l` (linear monitor). In the re-entrant shape, where the resumed body's abort comes from another clause of `H` (R-resume-reentered-clause-aborts), the A edge at `resume` has two causes, the envelope and `t.throw`, and both are narrowed.
//~ ERROR R-Bound @11
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct L: linear {}
fn eat(l: L) -> Unit { discard l }
effect P { once op a() -> Unit; }
handler H[al: Alloc] for P { once a() cont k { let l = L {}; resume k(()); eat(l); () } }
fn main[al: Alloc]() -> Unit { with t = Catch { with h = H[al] { h.a(); t.throw("x") } } }
