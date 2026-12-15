// corpus.md §5.S.7 R-mut-copy-finally-handler-nested ❌ R-HandOut, R-Loan: R-mut-copy-state-nested in a handler with a `finally` (hunt i16) (decision 7940)
// As R-mut-copy-state-nested.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Z { tail op z() -> Int; }
handler HZ(mut q: &mut Int) for Z { tail z() { with a = HS(self.q) { let p = a.peek(); *self.q = 7; *p } } finally { () } }
fn main() -> Int { let n = 1; with z = HZ(&mut n) { z.z() } }
