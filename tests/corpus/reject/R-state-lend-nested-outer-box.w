// corpus.md §5.S.2 R-state-lend-nested-outer-box ❌ R-HandOut, R-Loan: an inner instance `c` built on the outer `a.get()` (`&mut *self.h`) lends `&**self.h`; `a.poke()` replaces the box while `c`'s result lives
// `a.get()` borrows `a`'s state exclusively (decision 7805), and `c`'s state holds it, so `c`'s result reaches `a`'s state: `a.poke()` conflicts with it.
//~ ERROR R-HandOut @8
//~ ERROR R-HandOut @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation receiver-loan
effect Pm { tail op get() -> &mut Box[heap] Int; tail op poke() -> Unit; }
handler HM[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pm { tail get() { &mut *self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
effect Pk { tail op peek() -> &Int; }
handler HP(mut h: &mut Box[heap] Int) for Pk { tail peek() { &**self.h } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with a = HM[al](&mut b) { with c = HP(a.get()) { let p = c.peek(); a.poke(); *p } }; destroy[al] b; v }
