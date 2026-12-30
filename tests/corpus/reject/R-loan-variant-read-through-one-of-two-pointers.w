// corpus.md §5.K.208 R-loan-variant-read-through-one-of-two-pointers ❌ R-Loan: the value stored through `s.b` holds a shared borrow through the `&mut` that `s.a` leads to
// Found by breaking the self-hosted check: without what `Lending::is_frozen` (excl.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Loan @10
//~ UNCHECKED outcome
struct In: forget copy { u: Int,}
enum E: forget { A(&mut In), Q(&Int), P(&Int, &mut In), Z }
struct R2: forget { a: &mut E, b: &mut E }
fn rd(e: &E) -> Int { match &*e { A(m) => 0, Q(p) => **p, P(p, m) => **p, Z => 0 } }
fn u2(r: &mut R2) -> Int { rd(&*r.b) }
fn main() -> Int { let y = 3; let z = &y; let e1 = Z; let e2 = Z; let r = R2 { a: &mut e1, b: &mut e2 }; let s = &mut r; let x2 = replace(&mut *s.b, Q(match &*s.a { A(q) => &(**q).u, P(p, q) => &(**q).u, Q(p) => *p, Z => z })); let n = u2(s);  n }
