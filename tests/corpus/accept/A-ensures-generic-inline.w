// corpus.md §5.W.3 A-ensures-generic-inline ✅ R-EntryFact: a generic callee sees the `&gz` it is handed only at its own type parameter, which no capability or callback of it names (R-OverflowFact clause 7), so its call writes nothing and stands inline for its result's ghost: `array_get(&a, f<usize>(&gz, 9))` is accepted as its `let` form is (R-EntryFact clause 3; the `ensures` hunt's gap g4)
//~ OUTCOME value 3
fn f<T>(t: &T, x: usize) -> usize ensures result < 8 { if x < 8usize { x } else { 7usize } }
fn main() -> usize {
    let a = array_repeat(3usize, 8usize);
    let gz = 0usize;
    array_get(&a, f<usize>(&gz, 9usize))
}
