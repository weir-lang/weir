// corpus.md §5.S.7 R-mut-copy-box-replace-param ❌ R-HandOut, R-Loan: `let q = r` of a `&mut Box` parameter, the instance on `q`, then `replace(r, …)` and destroy while `p` borrows into the box (hunt h24) (decision 7940)
// The copy's reborrow is ended by `replace(r, …)`; unchecked, `*p` reads the destroyed box.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation object-liveness
effect Pk2 { tail op peek() -> &Int; }
handler HB(mut h: &mut Box[heap] Int) for Pk2 shared { tail peek() { &**self.h } }
fn g[al: Alloc[heap]](r: &mut Box[heap] Int) -> Int { let q = r; with a = HB(q) { let p = a.peek(); let o = replace(r, new[al] (7)); destroy[al] o; *p } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let v = g[al](&mut b); destroy[al] b; v }
