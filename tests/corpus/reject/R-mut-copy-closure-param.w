// corpus.md §5.S.7 R-mut-copy-closure-param ❌ R-HandOut, R-Loan: a closure's `&mut` parameter `x` is copied into an instance and written while `p` lives (hunt h27) (decision 7940)
// A closure parameter is received storage as a function's: the copy is the reborrow `&mut *x`.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn app(f: fn(&mut Int) -> Int, r: &mut Int) -> Int { f(r) }
fn main() -> Int { let n = 1; app(|x: &mut Int| -> Int { with a = HS(x) { let p = a.peek(); *x = 5; *p } }, &mut n) }
