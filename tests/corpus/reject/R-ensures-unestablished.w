// corpus.md §5.W.3 R-ensures-unestablished ❌ R-EnsureFact: `bad` declares `result <= 31` and returns its parameter, which no fact bounds; run unchecked, the caller's index 40 into 32 elements fires the `fact` monitor at `array_get`
// The atom is checked at every return of the body; the caller relied on it, which is where a false result fact is caught at run time.
//~ ERROR R-EnsureFact @6
//~ UNCHECKED violation fact
fn bad(n: usize) -> usize ensures result <= 31 {
    n
}
fn main() -> usize {
    let a = array_repeat(3usize, 32usize);
    array_get(&a, bad(40usize))
}
