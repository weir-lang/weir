// corpus.md §5.S.7 R-mut-copy-match-binder ❌ R-HandOut, R-Loan: `Some(r)` is matched by value and the instance is built on the binder `m`; `*r = 5` while `p` lives (hunt i04) (decision 7940)
// The `Option` literal's payload is a reborrow of `*r` (a `copy` holder), and the binder `m` copies it out again.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
fn g(o: Option<&mut Int>, r: &mut Int) -> Int { 0 }
fn h(r: &mut Int) -> Int { let o = Some<&mut Int>(r); match o { Some(m) => with a = HS(m) { let p = a.peek(); *r = 5; *p }, None => 0 } }
fn main() -> Int { let n = 1; h(&mut n) }
