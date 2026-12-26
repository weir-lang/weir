// corpus.md §5.K.208 R-loan-a-closure-over-an-ended-view-called-twice ❌ R-Loan: the closure writes `b` whole and then through `s`; it is told of where it is written and at its first call
// Found by breaking the self-hosted check: with a mutant of `Web::reach` (web.weir) it told otherwise, and no other case showed it.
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
    run(f);
    1
}
