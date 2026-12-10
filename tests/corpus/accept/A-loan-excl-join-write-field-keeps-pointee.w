// corpus.md §5.K.54 A-loan-excl-join-write-field-keeps-pointee ✅ R-Loan: a write through a borrow of either of two structs ends no loan of what their fields point to
// (kills `src/check/loans.rs:554:9: replace Checker<'_>::direct_storage -> BTreeSet<usize> with BTreeSet::new()`, `src/check/loans.rs:556:53: replace && with || in Checker<'_>::direct_storage` and `src/check/loans.rs:556:56: delete ! in Checker<'_>::direct_storage`) `q` holds two loans, so its target is the storage it points to directly, `s1` and `s2`; `x`, which their fields borrow, lies behind them, so `(*q).v = 5` leaves `rx`'s loan of `x` live. Value 6.
//~ OUTCOME value 6
struct S: forget { p: &Int, v: Int }
fn main() -> Int {
    let x = 1;
    let s1 = S { p: &x, v: 0 };
    let s2 = S { p: &x, v: 0 };
    let rx = &x;
    let q = if x == 1 { &mut s1 } else { &mut s2 };
    (*q).v = 5;
    *rx +% s1.v
}
