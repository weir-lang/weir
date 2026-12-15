// corpus.md §5.S.2 R-state-lend-declared-self-box ❌ R-HandOut, R-Loan: an op declared `-> &{self} Int` lending `&**self.h`; `c.poke()` replaces the box while the result lives
// `&{self}` admits the state, which the result now borrows (decision 7805): `c.poke()` conflicts with it.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation receiver-loan
effect Pd { tail op peek() -> &{self} Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pd { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with c = HP[al](&mut b) { let p = c.peek(); c.poke(); *p }; destroy[al] b; v }
