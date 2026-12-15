// corpus.md §5.S.7 R-mut-copy-loop-instance ❌ R-HandOut, R-Loan: the instance is built and written through `r` on each pass of a counted loop (hunt h16) (decision 7940)
// Each pass's construction reborrows `*r`; the write in the body ends it while `p` lives.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { let t = 0; for i in 0..2 { t = with a = HS(r) { let p = a.peek(); *r = 5; *p }; }; t }
fn main() -> Int { let n = 1; g(&mut n) }
