// corpus.md §5.W.3 A-ensures-two-atoms ✅ R-EnsureFact: two atoms over one result, `result >= 1` and `result < 8`, are assumed over one ghost term, so `r` bound to the call meets both `sub_proved(r, 1)` and an 8-element array's index
// One fresh ghost per path of the result the atoms name (R-EnsureFact clause 3), shared by every atom naming that path.
//~ OUTCOME value 3
fn f(x: usize) -> usize ensures result >= 1, result < 8 {
    if x < 8usize { if 1usize <= x { x } else { 1usize } } else { 7usize }
}
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let r = f(30usize);
    let i = sub_proved(r, 1usize);
    array_get(&a, r)
}
