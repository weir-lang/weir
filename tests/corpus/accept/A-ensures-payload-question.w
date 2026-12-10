// corpus.md §5.W.3 A-ensures-payload-question ✅ R-EnsureFact: `let i = match find(s) { Some(v) => v, None => return … }`, the surface's `?`, stands for the payload's ghost, so `i` keeps `i < s.len` after the `match` and indexes the view
// A `match` whose one arm that does not diverge returns its payload binder is that payload as a value of the fragment (clause 5).
//~ OUTCOME value 9
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8) -> Option<usize> ensures Some(i) => i < b.len {
    if 2usize < b.len { Some<usize>(2usize) } else { None<usize>() }
}
fn first(b: &Slice[_] u8) -> Option<u8> {
    let i = match find(b) {
        Some(v) => v,
        None => return None<u8>(),
    };
    Some<u8>(slice_get<u8>(b, i))
}
fn main() -> u8 {
    let a = array_repeat(9u8, 4usize);
    match first(array_view(&a)) { Some(v) => v, None => 0u8 }
}
