// corpus.md §5.K.152 R-loan-hand-struct-overlap ❌ R-Loan: `&mut x.a` handed beside a value one of whose loans lends `x.a` or all of `x`: a struct's second field, a struct behind a borrow, a borrow an `&mut` parameter's storage was given of itself, and a struct holding an `&mut`, which reaches its storage whole
//~ ERROR R-Loan @12
//~ ERROR R-Loan @16
//~ ERROR R-Loan @17
//~ ERROR R-Loan @20
struct X: forget { a: Int, b: Int }
struct P: forget copy { r: &Int, s: &Int }
struct M: forget { r: &mut Int }
struct T: forget { x: &mut X, p: &Int }
fn f(m: &mut Int, p: P) -> Int { *m = 1; *p.s }
fn g(x: &mut X, p: &P) -> Int { x.a = 1; *p.s }
fn second(x: &mut X, k: &Int) -> Int { f(&mut x.a, P { r: k, s: &x.a }) }
fn h(x: &mut X, n: &Int) -> Int { x.a = 1; *n }
fn i(m: &mut Int, h: M) -> Int { *m = 1; *h.r = 2; *m }
fn main() -> Int {
    let x = X { a: 0, b: 2 }; let k = 1; let p = P { r: &k, s: &x.a }; let one = g(&mut x, &p);
    let two = i(&mut x.a, M { r: &mut x.b });
    one +% two +% second(&mut x, &k)
}
fn own(t: &mut T) -> Int { let n = &t.x.a; h(t.x, n) }
