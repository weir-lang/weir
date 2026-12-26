// corpus.md §5.K.208 R-loan-a-mutable-borrow-given-to-two-handlers-and-an-abort ❌ R-Loan, R-HandOut: `s.m` is given to `HS` while `HY` holds it; `peek` reads by the second and `wait` enters the first
// Found by breaking the self-hosted check: with a mutant of `aborts` (origin.weir) it told otherwise, and no other case showed it.
//~ ERROR R-HandOut @7
//~ ERROR R-Loan @15
//~ UNCHECKED outcome
effect Pk2 { tail op peek() -> &Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek() { &*self.h } }
effect Y { raise op wait() -> Unit; }
handler HY(mut q: &mut Int) for Y { raise wait() {} }
struct S: forget { m: &mut Int }
fn main() -> Int {
    let n = 1;
    let r = &mut n;
    let s = S { m: r };
    with y = HY(s.m) { with a = HS(s.m) { let p = a.peek(); y.wait(); } };
    0
}
