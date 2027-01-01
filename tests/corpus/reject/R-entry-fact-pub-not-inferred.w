// corpus.md §5.W.3 R-entry-fact-pub-not-inferred ❌ R-EntryFact: a `pub` function declares its entry facts
// A `pub` interface is declared, not inferred (design decision 45): `at` must write `requires i < v.len`.
//~ ERROR R-EntryFact @5
use std::buf::{Buf, Buf::index as buf_get};
pub fn at(v: &Buf<Int>, i: usize) -> Int { buf_get<Int>(v, i) }
fn main() -> Int { 0 }
