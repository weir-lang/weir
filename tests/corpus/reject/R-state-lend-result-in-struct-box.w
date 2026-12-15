// corpus.md §5.S.2 R-state-lend-result-in-struct-box ❌ R-HandOut, R-Loan: R-state-lend-two-clauses-box with the result stored in a struct, `W { r: c.peek() }`, read after `c.poke()`
// The struct holds what the result borrows, the instance's state (decision 7805): `c.poke()` conflicts with it while `s` lives.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation receiver-loan
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk2 { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
struct W: forget { r: &Int }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HP[al](&mut b) { let s = W { r: c.peek() }; c.poke(); *s.r }; destroy[al] b; v }
