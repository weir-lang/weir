// corpus.md §5.S.2 R-state-lend-mut-result-box ❌ R-HandOut, R-Loan: `get` lends `&mut **self.h` over state `h: &mut Box[heap] Int`; `c.poke()` replaces the box while `m` lives
// An `&mut` result reborrowed through the state's `&mut` and `Box` borrows the state exclusively (decision 7805).
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Pm { tail op get() -> &mut Int; tail op poke() -> Unit; }
handler HM[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pm { tail get() { &mut **self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HM[al](&mut b) { let m = c.get(); c.poke(); *m }; destroy[al] b; v }
