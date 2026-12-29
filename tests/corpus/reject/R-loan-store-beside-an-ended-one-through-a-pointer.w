// corpus.md §5.D.1 R-loan-store-beside-an-ended-one-through-a-pointer ❌ R-Loan: `ro(m)` ends the `&mut` that `s.a` holds, and the store in `s.b`, which leaves it there, uses it
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
enum E: forget { A(&mut Int), Q(&Int), Z }
struct V: forget { a: E, b: E }
fn ro(x: &mut Int) -> &Int { &*x }
fn go(s: &mut V) -> Int { match &mut s.a { A(m) => { **m = 5; }, Q(p) => (), Z => () }; match &s.b { A(m) => 0, Q(p) => **p, Z => 0 } }
fn f(s: &mut V, m: &mut Int) -> Int { s.a = A(&mut *m); s.b = Q(ro(m)); go(s) }
fn main() -> Int { let o = 1; let v = V { a: Z, b: Z }; f(&mut v, &mut o) }
