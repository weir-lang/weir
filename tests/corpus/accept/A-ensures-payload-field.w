// corpus.md §5.W.3 A-ensures-payload-field ✅ R-EnsureFact: `span` declares `Some(p) => p.hi < b.len` of a struct payload; the arm binding `p` gets `p.hi`'s ghost and its fact, and `p.lo`, which no atom names, gets none and is not used as an index
// A guard's binder has the field paths of its payload as `result` has a struct result's (clause 1); the arm binds each named path of the binder to its ghost.
//~ OUTCOME value 3
use std::slice::{get as slice_get};
struct Sp: forget copy { lo: usize, hi: usize }
fn span(b: &Slice[_] u8) -> Option<Sp> ensures Some(p) => p.hi < b.len {
    if 2usize < b.len { Some<Sp>(Sp { lo: 1usize, hi: 2usize }) } else { None<Sp>() }
}
fn main() -> u8 {
    let a = [1u8, 1u8, 3u8, 4u8];
    let s = array_view(&a);
    match span(s) { Some(p) => slice_get<u8>(s, p.hi), None => 0u8 }
}
