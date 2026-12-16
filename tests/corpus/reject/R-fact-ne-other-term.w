// corpus.md §5.W.1 R-fact-ne-other-term ❌ R-EntryFact: `i <= bytes_len(t)` beside `i != bytes_len(u)` gives nothing tighter, the disequality being of another term, so `byte_at(t, i)` is refused; run unchecked with `i` at `t`'s length it reads past `t` and fires the `fact` monitor
//~ ERROR R-EntryFact @6
//~ UNCHECKED violation fact
pub fn at(t: &Slice u8, u: &Slice u8, i: usize) -> u8 {
    if i <= bytes_len(t) {
        if i == bytes_len(u) { 0u8 } else { byte_at(t, i) }
    } else { 0u8 }
}
fn main() -> u8 { at(b"abc", b"ab", 3usize) }
