// corpus.md §5.S.2 R-state-lend-clause-across-resume-box ❌ R-Loan: a `linear` clause holds `s = &**self.h` across `resume k(())`, during which the body's `c.poke()` replaces the box
// `s` borrows the clause's own state (decision 7805), which `resume` lends to the body's uses of the instance (R-Loan clause 5).
//~ ERROR R-Loan @6
//~ UNCHECKED violation receiver-loan
effect Y { linear op wait() -> Unit; tail op poke() -> Unit; }
handler HY[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Y { linear wait() cont k { let s = &**self.h; let r = resume k(()); *s +% r } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HY[al](&mut b) { c.wait(); c.poke(); 0 }; destroy[al] b; v }
