// corpus.md §5.S.7 R-mut-copy-closure-before-with ❌ R-HandOut, R-Loan: R-mut-copy-closure-capture with the closure made before the instance (hunt i08) (decision 7940)
// The construction's reborrow is ended by the call of the closure that writes through `r`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { let c = || -> Unit { *r = 5 }; with a = HS(r) { let p = a.peek(); c(); *p } }
fn main() -> Int { let n = 1; g(&mut n) }
