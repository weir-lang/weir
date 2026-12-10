// corpus.md §5.K.201 R-typebound-same-type-two-sites ❌ R-TypeBound: a written type failing a bound is reported at each place it is written, not only the first
// `W<S>` is written twice in `f`'s parameters; each site misses `T: copy`. A walk that reported is never kept in the well-formedness memo (decision 6042, `WfMemo`), so the second `W<S>` is walked and reported too. (kills `src/check/mod.rs:822:47: replace + with * in Checker<'p>::err_blamed`, `1097:17`, `1097:23` and `1097:55: replace && with || in Checker<'p>::check_ty_wf_in` and `1097:46: replace == with != in Checker<'p>::check_ty_wf_in`: no report would count in `wf_marks`, or a walk would be kept whatever it reported, so the first walk's `W<S>` was kept and the second site went unreported)
//~ ERROR R-TypeBound @7
//~ ERROR R-TypeBound @8
struct S: forget { n: Int }
struct W<T: copy>: forget { t: Int }
fn f(a: W<S>,
     b: W<S>) -> Int {
    0
}
fn main() -> Int {
    0
}
