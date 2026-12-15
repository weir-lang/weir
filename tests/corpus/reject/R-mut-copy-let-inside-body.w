// corpus.md §5.S.7 R-mut-copy-let-inside-body ❌ R-HandOut, R-Loan: `let q = r; *q = 5` inside the `with` body while `p` lives (hunt i10) (decision 7940)
// The copy `q` is a reborrow of `*r` that ends the instance's overlapping loan of `*r`, so `*p` after it is R-Loan.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { with a = HS(r) { let p = a.peek(); let q = r; *q = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
