// corpus.md §5.W A-int-wrapping-block ✅ R-Convert, R-PanicSite
// The Core W elaboration of a `wrapping { … }` block (design decision 48): `+ - *` elaborate to `+% -% *%` and perform nothing under an empty row.
//~ OUTCOME value 4
pub fn hash_step(acc: u32, byte: u8) -> u32 {
    let wide = from<u8, u32>(byte);
    let raw = (acc +% wide) *% 5 -% 6;
    if raw == 4 { if raw <= 4 { if raw >= 4 { if raw > 3 { if raw < 5 { raw } else { 0 } } else { 0 } } else { 0 } } else { 0 } } else { 0 }
}
fn main() -> u32 {
    hash_step(1, 1)
}
//| fn checksum(buf: &[u8]) -> u32 { let mut s: u32 = 0; wrapping { for b in buf { s = s + u32::from(*b) } }; s }
