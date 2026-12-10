// corpus.md §5.W.25 A-array-index-halts ✅ R-PanicSite: `array_replace[p]` one past the end halts under the root's `Panic` with "index out of bounds", naming the index and the length (decisions 4350, 4442)
// The replaced value is never stored: the panic comes first.
//~ OUTCOME halt "index out of bounds: the len is 3 but the index is 3"
fn main[p: Panic]() -> Int {
    let a = [1, 2, 3];
    array_replace[p](&mut a, 3usize, 9)
}
