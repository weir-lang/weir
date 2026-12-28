// corpus.md §5.W A-panic-bounds-past-a-signed-length ✅ R-PanicSite: an index and a length past the largest `Int` are told as they are
//~ OUTCOME halt "index out of bounds: the len is 18446744073709551609 but the index is 18446744073709551609"
//~ TRACE fatal:index out of bounds: the len is 18446744073709551609 but the index is 18446744073709551609
fn main[p: Panic]() -> Int { panic_bounds[p](18446744073709551609usize, 18446744073709551609usize) }
