// corpus.md §5.S.2 R-state-lend-across-suspension-box ❌ R-HandOut, R-Loan: the result of `c.peek()` is held across another handler's `y.wait()`, then `c.poke()` replaces the box, then the result is read
// The suspension changes nothing: `p` borrows `c`'s state (decision 7805) when `c.poke()` runs.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @10
//~ UNCHECKED violation receiver-loan
effect Y { linear op wait() -> Unit; }
handler HY for Y { linear wait() cont k { resume k(()) } }
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk2 { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = with y = HY { with c = HP[al](&mut b) { let p = c.peek(); y.wait(); c.poke(); *p } }; destroy[al] b; v }
