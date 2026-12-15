// corpus.md §5.S.2 R-state-lend-two-clauses-box ❌ R-HandOut, R-Loan: `peek` lends `&**self.h` over state `h: &mut Box[heap] Int`, `poke` replaces and destroys the box, and the body reads the result after `c.poke()`
// Found by review (HDHunt h3, round r7600): a use after free. The result reborrowed through the state's `&mut` and `Box`, and lent nothing of the state, so `c.poke()` met no borrow of it. Under a reborrow through an `&mut` takes the path it was reached by (R-Loan clause 3, design decision 84) it borrows the state, which the exclusive use `c.poke()` conflicts with while `p` lives.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk2 { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HP[al](&mut b) { let p = c.peek(); c.poke(); *p }; destroy[al] b; v }
