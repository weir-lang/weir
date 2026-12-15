// corpus.md §5.S.7 R-mut-copy-two-instances-outer-replace-box ❌ R-HandOut, R-Loan: R-mut-copy-two-instances-outer-write with a `Box` the outer clause replaces and destroys (decision 7940)
// Unchecked, the inner borrow reads the destroyed box: object-liveness.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @10
//~ UNCHECKED violation object-liveness
effect Pk2 { tail op peek() -> &Int; }
handler HB(mut h: &mut Box[heap] Int) for Pk2 shared { tail peek() { &**self.h } }
effect Y { linear op wait() -> Unit; }
handler HY[al: Alloc[heap]](mut q: &mut Box[heap] Int) for Y { linear wait() cont k { let o = replace(self.q, new[al] (7)); destroy[al] o; resume k(()) } }
fn main[al: Alloc]() -> Int { let b = new[al] (1); let r = &mut b; let v = with y = HY[al](r) { with a = HB(r) { let p = a.peek(); y.wait(); *p } }; destroy[al] b; v }
