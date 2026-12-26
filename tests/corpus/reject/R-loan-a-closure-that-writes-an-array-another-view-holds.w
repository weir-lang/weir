// corpus.md §5.K.208 R-loan-a-closure-that-writes-an-array-another-view-holds ❌ R-Loan: the closure writes `b` whole and then through `s`, which borrows it mutably, and `run` calls it
// Found by breaking the self-hosted check: with a mutant of `Run::is_ended_at` (lent.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Loan @12
//~ ERROR R-Loan @14
//~ UNCHECKED violation borrow-liveness
fn run(g: fn() -> Unit) -> Unit { g() }
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice_mut[p](array_view_mut(&mut b), 1, 4);
    let f = || -> Unit {
        loop { b = array_repeat(0u8, 4); break; };
        put_str[p](s, 0usize, "x");
    };
    run(f);
    1
}
