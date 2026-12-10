// corpus.md §5.S.6 R-noalias-struct-field ❌ R-Loan: an `&mut` handed beside an `&mut` of a struct whose field holds its copy, written through the field during the call (decision 7970)
// R-Loan *Handing*: argument 2 reaches what argument 1 may write. Unchecked, `g` writes `n` through `a`, then through `(*c).r`, then reads `*a`: `noalias`.
//~ ERROR R-Loan @16
//~ UNCHECKED violation noalias
struct C: forget { r: &mut Int }
fn g(a: &mut Int, c: &mut C) -> Int {
    *a = 1;
    *(*c).r = 2;
    *a
}
fn main() -> Int {
    let n = 0;
    let a = &mut n;
    let b = a;
    let cc = C { r: b };
    g(a, &mut cc)
}
