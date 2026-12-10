// corpus.md §5.W.16 R-const-size-of-facts ❌ R-EntryFact: a `size_of` read through a `const` is its number, so an index at it is out of range; one read in a body is a `usize` with no fact, so an index at it is unproved (decision 9610)
// `N` is 64 / 8 = 8, and a proved `array_get(&xs, N)` of the `Array[8] usize` it sizes is out of range. `s = size_of<u64>()` in the body is 8 at run time, inside `ys`'s 16, but no fact says so (a layout number gives no fact, as R-LayoutConst's draft says of every one), so the proved get at `s` is unproved too. Run unchecked, the `fact` monitor fires at the first.
//~ ERROR R-EntryFact @9
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
const N: usize = div[Panic](64usize, size_of<u64>());
fn main() -> usize {
    let xs = array_repeat(0usize, N);
    let a = array_get(&xs, N);
    let ys = array_repeat(0usize, 16usize);
    let s = size_of<u64>();
    let b = array_get(&ys, s);
    a +% b
}
