// corpus.md §5.S.7 R-mut-copy-param-instance-replace-box ❌ R-HandOut, R-Loan: R-mut-copy-param-instance-write with a `Box` the parameter points to, replaced and destroyed while `p` borrows into it (decision 7940)
// The write is `replace(r, …)` and the old box is destroyed, so unchecked the read of `*p` is object-liveness.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation object-liveness
effect Pk2 { tail op peek() -> &Int; }
handler HB(mut h: &mut Box[heap] Int) for Pk2 shared { tail peek() { &**self.h } }
fn g[al: Alloc[heap]](r: &mut Box[heap] Int) -> Int { with a = HB(r) { let p = a.peek(); let o = replace(r, new[al] (7)); destroy[al] o; *p } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = g[al](&mut b); destroy[al] b; v }
