// corpus.md §5.W.1 R-fact-shift-too-small ❌ R-EntryFact: a `u8` shifted right by 3 is at most 31, which does not prove an index into 16 bytes
// Clause 18 bounds `x >> k` by `255 >> 3` (decision 9590). Unchecked, `200 >> 3` is 25 and the byte read fires `fact`.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn hex(x: u8) -> u8 {
    let digits = b"0123456789abcdef";
    byte_at(digits, from<u8, usize>(shr_proved(x, 3u8)))
}
fn main() -> u8 { hex(200u8) }
