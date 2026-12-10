// corpus.md §5.W A-int-wrap-sum ✅ R-Convert, R-PanicSite
// Wrapping arithmetic (`+%`, `-%`, `*%`) and lossless widening (`from<u8, u32>`) perform nothing; `checksum` has an empty row.
//~ OUTCOME value 256
pub fn checksum(a: u8, b: u8) -> u32 {
    let s: u32 = 0;
    s = 260 +% from<u8, u32>(a);
    s = 0;
    let s = s +% from<u8, u32>(a);
    s +% from<u8, u32>(b)
}
fn main() -> u32 {
    checksum(255, 1)
}
//| fn checksum(buf: &[u8]) -> u32 { let mut s: u32 = 0; for b in buf { s = s +% u32::from(*b) }; s }
