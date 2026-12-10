// corpus.md §5.W.3 R-ensures-closure-value ❌ R-EntryFact: `three` declares `result <= 3`, and the closure `g` calls it by name, but a call of the closure value is no call of `three`: its result has no facts, and the caller's index is R-EntryFact
// Only a direct call of a function by name assumes its declared atoms; closures are not summarised (decision 38).
//~ ERROR R-EntryFact @8
fn three(x: usize) -> usize ensures result <= 3 { if x < 3usize { x } else { 3usize } }
fn main() -> usize {
    let a = array_repeat(1usize, 4usize);
    let g = |x: usize| -> usize { three(x) };
    array_get(&a, g(9usize))
}
