// corpus.md §5.S.6 R-noalias-option-payload ❌ R-Loan: an `&mut` handed beside an `Option` holding its copy, written through the payload during the call (decision 7970)
// R-Loan *Handing*: `Some(b)` reaches what argument 1 may write. Unchecked, `g` writes `n` through `a`, then through the payload `x`, then reads `*a`: `noalias`.
//~ ERROR R-Loan @17
//~ UNCHECKED violation noalias
fn g(a: &mut Int, o: Option<&mut Int>) -> Int {
    *a = 1;
    match o {
        Some(x) => { *x = 2 },
        None => {},
    };
    *a
}
fn main() -> Int {
    let n = 0;
    let a = &mut n;
    let b = a;
    g(a, Some<&mut Int>(b))
}
