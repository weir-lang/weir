// corpus.md §5.K.33 R-with-lock-two-params ❌ W-Type: a `with_lock` callback takes exactly one parameter
// (kills `src/check/calls.rs:2916:26: replace match guard f.rparams.is_empty() && f.caps.is_empty() && f.params.len() == 1 with true in Checker<'p>::check_with_lock`, `src/check/calls.rs:2916:47: replace && with || in Checker<'p>::check_with_lock`, `src/check/calls.rs:2916:68: replace && with || in Checker<'p>::check_with_lock`) a two-parameter closure is not `fn(&mut T) -> U`.
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn main[l: Lock]() -> Int {
    let m = mutex(1);
    l.with_lock(&m, |p: &mut Int, q: Int| -> Int { *p +% q })
}
