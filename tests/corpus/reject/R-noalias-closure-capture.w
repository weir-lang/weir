// corpus.md §5.S.6 R-noalias-closure-capture ❌ R-Loan: an `&mut` handed beside a closure capturing its copy, which writes through it during the call (decision 7970)
// R-Loan *Handing*: the closure's capture `b` reaches what argument 1 may write. Unchecked, `f()` writes `n` through `b`, then `g` reads `*a`: `noalias` (a read through the parameter and a write by another route).
//~ ERROR R-Loan @13
//~ UNCHECKED violation noalias
fn g(a: &mut Int, f: fn() -> Unit) -> Int {
    f();
    *a
}
fn main() -> Int {
    let n = 0;
    let a = &mut n;
    let b = a;
    g(a, || -> Unit { *b = 2 })
}
