// corpus.md §5.K.2 R-noalias-closure-writes-scalar-local ❌ R-Loan: a closure writes by name the scalar local a `&mut` argument beside it borrows
// As `R-noalias-closure-reads-scalar-local`, with the access by name an assignment: the interpreter's store over a scalar local stands aside while the `noalias` monitor watches (decision 12274), so unchecked the monitor reports the write through another route during `run`'s call.
//~ ERROR R-Loan @8
//~ UNCHECKED violation noalias
fn run(f: fn(&mut Int) -> Unit, p: &mut Int) -> Unit { f(p) }
fn main() -> Int {
    let n = 0;
    run(|p: &mut Int| -> Unit { let y = *p; n = 7; *p = y; }, &mut n);
    n
}
