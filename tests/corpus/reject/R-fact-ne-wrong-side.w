// corpus.md §5.W.1 R-fact-ne-wrong-side ❌ R-EntryFact: `bytes_len(t) <= i` and `i != bytes_len(t)` give `bytes_len(t) < i`, never `i < bytes_len(t)`, so `byte_at(t, i)` is refused; run unchecked with `i` past the length it reads past `t` and fires the `fact` monitor
//~ ERROR R-EntryFact @6
//~ UNCHECKED violation fact
pub fn at(t: &Slice u8, i: usize) -> u8 {
    if bytes_len(t) <= i {
        if i == bytes_len(t) { 0u8 } else { byte_at(t, i) }
    } else { 0u8 }
}
fn main() -> u8 { at(b"abc", 4usize) }
