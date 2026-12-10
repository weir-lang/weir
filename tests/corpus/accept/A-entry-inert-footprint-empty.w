// corpus.md §5.W.3 A-entry-inert-footprint-empty ✅ R-EntryFact: an argument calls a function handed `&mut v` whose footprint is empty
// `peek` only reads through its `&mut`, so its summary records no footprint (R-Footprint) and the call changes no term: `i < v.len` still stands for `get`'s `i < v.len`. Value 6.
//~ OUTCOME value 6
struct V: forget { len: usize }
fn peek(v: &mut V) -> usize { v.len }
fn get(v: &V, i: usize, k: usize) -> usize requires i < v.len { i +% k }
fn main() -> usize {
    let v = V { len: 4usize };
    let i = 2usize;
    if i < v.len { get(&v, i, peek(&mut v)) } else { 0usize }
}
