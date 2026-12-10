// corpus.md §5.S.6 R-noalias-constructor-arg ❌ R-Loan: an `&mut` handed beside a struct literal holding its copy, by value, written through the copy during the call (decision 7970)
// R-Loan *Handing*: the constructor argument `C { r: b }` reaches what argument 1 may write. Unchecked, `g` writes `n` through `a`, then through `c.r`, then reads `*a`: `noalias`.
//~ ERROR R-Loan @15
//~ UNCHECKED violation noalias
struct C: forget copy { r: &mut Int }
fn g(a: &mut Int, c: C) -> Int {
    *a = 1;
    *c.r = 2;
    *a
}
fn main() -> Int {
    let n = 0;
    let a = &mut n;
    let b = a;
    g(a, C { r: b })
}
