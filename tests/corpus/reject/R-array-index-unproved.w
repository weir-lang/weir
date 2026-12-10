// corpus.md §5.W.25 R-array-index-unproved ❌ R-EntryFact: a proved element built-in needs `i < a.len`, and nothing bounds `i = 5usize` by the array's 2; run unchecked, the `fact` monitor stops the read (decision 4350)
// `a.len` is the constant 2; the index is a local the checker knows is 5, so `5 < 2` is not entailed. The `[p]` form `array_get[p](&a, i)` would be accepted and panic.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn main() -> Int {
    let a = [1, 2];
    let i = 5usize;
    array_get(&a, i)
}
