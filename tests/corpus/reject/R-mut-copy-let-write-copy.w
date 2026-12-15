// corpus.md §5.S.7 R-mut-copy-let-write-copy ❌ R-HandOut, R-Loan: the instance is built on the parameter `r` and the write goes through an earlier copy `q = r` (hunt h10) (decision 7940)
// `q` holds the reborrow `&mut *r` taken before the instance's; the construction reborrows `r` again, ending `q`'s loan, and `*q = 5` uses it ended.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { let q = r; with a = HS(r) { let p = a.peek(); *q = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
