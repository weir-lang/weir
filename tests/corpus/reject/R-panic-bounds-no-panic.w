// corpus.md §5.W R-panic-bounds-no-panic ❌ R-PanicSite
// `panic_bounds` always panics, so calling it without a `Panic` capability is R-PanicSite (`UNCHECKED violation ambient`: the run reaches it with none to perform on).
//~ ERROR R-PanicSite @6
//~ UNCHECKED violation ambient
pub fn at(i: usize, len: usize) -> Int {
    if i < len { 1 } else { panic_bounds(i, len) }
}
fn main() -> Int {
    at(4usize, 2usize)
}
