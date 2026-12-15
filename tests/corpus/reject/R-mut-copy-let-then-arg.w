// corpus.md §5.S.7 R-mut-copy-let-then-arg ❌ R-HandOut, R-Loan: `let q = r` copies the parameter and the instance is built on `q`; `*r = 5` while `p` lives (hunt h09) (decision 7940)
// A `let` copy is the reborrow `&mut *r`; the instance built on `q` holds a loan taken through it, which the write through `r` ends.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { let q = r; with a = HS(q) { let p = a.peek(); *r = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
