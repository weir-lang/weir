// corpus.md §5.W.15 A-bit-ops-fixed ✅ R-PanicSite
// `bit_not` complements a fixed-width value within its own width (decision 446): `bit_not(5u8)` is `250` and `bit_not(5i16)` is `-6`; `bit_xor(12u16, 10u16)` is `6` and `bit_and(12u16, 10u16)` is `8`.
//~ OUTCOME value 80594250
fn main() -> Int {
    let a = 5u8;
    let b = 5i16;
    let c = 12u16;
    let d = 10u16;
    let x = from<u8, Int>(bit_not(a));
    let y = from<i16, Int>(bit_not(b));
    let z = from<u16, Int>(bit_xor(c, d));
    let w = from<u16, Int>(bit_and(c, d));
    x +% y *% 1000 +% z *% 100000 +% w *% 10000000
}
