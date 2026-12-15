// corpus.md §5.S.7 R-mut-copy-param-excl-instance-replace-box ❌ R-HandOut, R-Loan: R-mut-copy-param-instance-replace-box under an exclusive receiver whose own clause could replace the box (decision 7940)
// The instance holds the reborrow `&mut *r` of the copy it was built on; `replace(r, …)` ends it while `p` lives.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation object-liveness
effect Pk2 { tail op peek() -> &Int; tail op poke() -> Unit; }
handler HP[al: Alloc[heap]](mut h: &mut Box[heap] Int) for Pk2 { tail peek() { &**self.h } tail poke() { let o = replace(self.h, new[al] (7)); destroy[al] o; } }
fn g[al: Alloc[heap]](r: &mut Box[heap] Int) -> Int { with a = HP[al](r) { let p = a.peek(); let o = replace(r, new[al] (7)); destroy[al] o; *p } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = g[al](&mut b); destroy[al] b; v }
