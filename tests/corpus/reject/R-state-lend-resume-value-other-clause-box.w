// corpus.md §5.S.2 R-state-lend-resume-value-other-clause-box ❌ R-HandOut, R-Loan: a `linear` clause resumes with `&**self.h`; `c.poke()` replaces the box while the value lives
// The `resume` value borrows the state (decision 7805), which `c.poke()` conflicts with.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Pk2 { linear op peek() -> &Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk2 { linear peek() cont k { resume k(&**self.h) } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HP[al](&mut b) { let p = c.peek(); c.poke(); *p }; destroy[al] b; v }
