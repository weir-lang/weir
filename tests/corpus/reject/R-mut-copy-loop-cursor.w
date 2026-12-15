// corpus.md §5.S.7 R-mut-copy-loop-cursor ❌ R-HandOut, R-Loan: `let cur = r` before a loop; each pass builds the instance on `cur` and writes `*r` (hunt i07) (decision 7940)
// The copy `cur` is taken before the loop; the instance's loan is taken through it and the write through `r` ends both.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { let cur = r; let t = 0; for i in 0..2 { t = with a = HS(cur) { let p = a.peek(); *r = 5; *p }; }; t }
fn main() -> Int { let n = 1; g(&mut n) }
