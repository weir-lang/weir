// corpus.md §5.S.2 R-loan-handle-mutex-callee ❌ R-Loan: a `with_lock` whose callback writes through an `&mut n` held in the `Mutex` payload ends a shared loan of `n` live across it (hole 6581)
// `&m`'s type reaches `&mut n` through the `Mutex` payload, so the call handed it writes `n` (`writer_ends_loans`, decision 6581), ending `w`'s loan `&n`.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[l: Lock]() -> Int {
    let n = 0;
    let m = mutex(S2 { r: &mut n });
    let w = &n;
    l.with_lock(&m, |p: &mut S2| -> Unit { *p.r = 5 });
    let x = *w;
    destroy m;
    x
}
