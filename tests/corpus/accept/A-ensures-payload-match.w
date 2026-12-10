// corpus.md §5.W.3 A-ensures-payload-match ✅ R-EnsureFact: `find` declares `Some(i) => i < b.len` and returns `Some(i)` only under `i < b.len`; the caller's `match` arm binding the payload of the call indexes the view by it with no test
// A guarded atom is judged at each construction of its variant among the returns and assumed where a by-value `match` arm of that variant binds the payload of the call (clause 5); `None` owes nothing.
//~ OUTCOME value 5
use std::slice::{get as slice_get};
fn find(b: &Slice[_] u8, c: u8) -> Option<usize> ensures Some(i) => i < b.len {
    let i = 0usize;
    loop {
        if i < b.len {
            if slice_get<u8>(b, i) == c { return Some<usize>(i) } else { () };
            i = add_proved(i, 1usize);
        } else { return None<usize>() }
    }
}
fn main() -> u8 {
    let a = array_repeat(5u8, 8usize);
    let s = array_view(&a);
    match find(s, 5u8) {
        Some(i) => slice_get<u8>(s, i),
        None => 0u8,
    }
}
