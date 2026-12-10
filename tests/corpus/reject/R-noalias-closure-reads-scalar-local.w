// corpus.md §5.K.2 R-noalias-closure-reads-scalar-local ❌ R-Loan: a closure reads by name the scalar local a `&mut` argument beside it borrows
// `run` gets `f` and `&mut n` together; `f` writes through its parameter, then reads `n` by name. The interpreter's copy of a scalar local stands aside while the `noalias` monitor watches (decision 12274), so unchecked the monitor reports the read through another route during `run`'s call.
//~ ERROR R-Loan @8
//~ UNCHECKED violation noalias
fn run(f: fn(&mut Int) -> Unit, p: &mut Int) -> Unit { f(p) }
fn main() -> Int {
    let n = 0;
    run(|p: &mut Int| -> Unit { *p = 1; let y = n; *p = y; }, &mut n);
    n
}
