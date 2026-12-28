// corpus.md §5.K R-escape-relayed-op-lends-what-its-own-capability-does ❌ R-Escape: the clause of `W` answers with what an op of the capability it was given lends, so `*q = &x` is a store in `r`
//~ ERROR R-Escape @8
//~ UNCHECKED violation borrow-liveness
effect E { tail op get() -> &mut &Int; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler H[fr: Free](k: Box[_] &mut &Int) for E { tail get() { reb(*self.k) } finally { let b = self.k; destroy b } }
handler W[e: E] for E { tail get() { e.get() } }
fn main[al: Alloc, fr: Free]() -> Int { let z = 1; let r = &z; { let x = 5; with h = H[fr](new[al] (&mut r)) { with w = W[h] { let q = w.get(); *q = &x; () } } }; let y = 9; *r }
