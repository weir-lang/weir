// corpus.md §5.W.3 R-entry-fact-field-set-from-match ❌ R-EntryFact: a view stored from a `match` has the length of the arm's, of which no fact here speaks
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
struct H: forget { v: &Slice u8, i: usize }
fn full(a: &Array[16] u8) -> &Slice u8 ensures result.len == 16usize { array_view(a) }
fn main() -> u8 {
    let a = array_repeat(7u8, 16usize); let b = array_repeat(9u8, 1usize); let s: &Slice u8 = array_view(&b);
    let h = H { v: full(&a), i: 15usize };
    if h.i < bytes_len(h.v) {
        h.v = match Some<Int>(1) { Some(z) => s, None => h.v };
        byte_at(h.v, h.i)
    } else { 0u8 }
}
