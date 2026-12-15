// corpus.md §5.S.7 R-mut-copy-holder-struct-copy-two ❌ R-HandOut, R-Loan: a `copy` struct copied `s2 = s`, the instance built on `s2.m`, and `*s.m = 5` (hunt i01) (decision 7940)
// Copying the holder reborrows what `s.m` points to, and `s2.m`'s copy reborrows again through that loan; the write through `s.m` ends both.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
struct S: forget copy { m: &mut Int }
fn g(r: &mut Int) -> Int { let s = S { m: r }; let s2 = s; with a = HS(s2.m) { let p = a.peek(); *s.m = 5; *p } }
fn main() -> Int { let n = 1; g(&mut n) }
