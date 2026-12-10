// corpus.md §5.W.3 R-ensures-return-unestablished ❌ R-EnsureFact: a `return n` under `n > 3` does not establish `result <= 3`, though the tail does; run unchecked, `bad(9)` returns 9 and indexes 4 elements
// Each `return e` is a return of the body, judged where `e` has been evaluated (R-EnsureFact clause 2).
//~ ERROR R-EnsureFact @6
//~ UNCHECKED violation fact
fn bad(n: usize) -> usize ensures result <= 3 {
    if n > 3usize { return n } else { () };
    0usize
}
fn main() -> usize {
    let a = array_repeat(5usize, 4usize);
    array_get(&a, bad(9usize))
}
