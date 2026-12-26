// corpus.md §5.K.152 A-loan-hand-struct-field-borrow ✅ R-Loan: `&mut x.a` handed beside a struct holding `&x.b` and beside a borrow of one, and an `&mut` parameter beside a borrow read out of what it points to: each value meets what is written only where a loan it holds lends (formerly R-Loan)
//~ OUTCOME value 2622
struct X: forget { a: Int, b: Int, c: Int }
struct P: forget copy { r: &Int, s: &Int }
struct T: forget { p: &Int, n: Int }
fn f(m: &mut Int, p: P) -> Int { *m = 1; *p.r }
fn g(m: &mut Int, p: &P) -> Int { *m = 5; *p.r *% 100 +% *p.s *% 10 }
fn up(t: &mut T, n: &Int) -> Int { t.n = t.n +% *n; t.n }
fn own(t: &mut T) -> Int { let p = t.p; up(t, p) }
fn main() -> Int {
    let x = X { a: 0, b: 2, c: 0 };
    let k = 20;
    let one = f(&mut x.a, P { r: &x.b, s: &k });
    let p = P { r: &k, s: &x.b };
    let two = g(&mut x.a, &p);
    let t = T { p: &k, n: 580 };
    one +% two +% own(&mut t)
}
