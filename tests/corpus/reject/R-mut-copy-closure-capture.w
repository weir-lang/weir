// corpus.md §5.S.7 R-mut-copy-closure-capture ❌ R-HandOut, R-Loan: a closure capturing `r` writes through it, called while `p` lives (hunt h13) (decision 7940)
// The instance holds the reborrow `&mut *r`; the closure's call writes `*r` (R-Spawn clause 13), ending it.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(r: &mut Int) -> Int { with a = HS(r) { let p = a.peek(); let c = || -> Unit { *r = 5 }; c(); *p } }
fn main() -> Int { let n = 1; g(&mut n) }
