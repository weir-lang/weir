// corpus.md §5.S.6 R-noalias-array-element ❌ R-Loan: an `&mut` handed beside an array holding its copy, written through the element during the call (decision 7970)
// R-Loan *Handing*: `[b]` reaches what argument 1 may write. Unchecked, `g` writes `n` through `a`, then through the element `q`, then reads `*a`: `noalias`.
//~ ERROR R-Loan @9
//~ ERROR R-Loan @16
//~ UNCHECKED violation noalias
fn g(a: &mut Int, xs: Array[1] &mut Int) -> Int {
    *a = 1;
    let q = array_get(&xs, 0usize);
    *q = 2;
    *a
}
fn main() -> Int {
    let n = 0;
    let a = &mut n;
    let b = a;
    g(a, [b])
}
