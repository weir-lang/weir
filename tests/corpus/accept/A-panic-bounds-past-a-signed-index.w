// corpus.md §5.W A-panic-bounds-past-a-signed-index ✅ R-PanicSite: `panic_bounds` names an index past what an `Int` holds as the `usize` it is (decision 16794)
//~ OUTCOME halt "index out of bounds: the len is 2 but the index is 18446744073709551609"
//~ TRACE fatal:index out of bounds: the len is 2 but the index is 18446744073709551609
fn main[p: Panic]() -> Int { panic_bounds[p](18446744073709551609usize, 2usize) }
