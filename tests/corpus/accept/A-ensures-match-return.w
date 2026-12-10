// corpus.md §5.W.3 A-ensures-match-return ✅ R-EnsureFact: `idx` returns from each arm of its tail `match`, one through a `return` in a branch, each at most 2, so its declared `result <= 2` holds, and the caller indexes a 3-element array by its call
// A tail `match` is a return at each arm's end, and a `return e` is one where it is.
//~ OUTCOME value 4
fn idx(o: Option<u8>) -> usize ensures result <= 2 {
    match o {
        Some(x) => if x < 3u8 { 1usize } else { return 2usize },
        None => 0usize,
    }
}
fn main() -> usize {
    let a = array_repeat(4usize, 3usize);
    array_get(&a, idx(Some<u8>(7u8)))
}
