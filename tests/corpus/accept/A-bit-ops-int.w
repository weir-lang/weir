// corpus.md §5.W.15 A-bit-ops-int ✅ R-PanicSite
// `bit_and`, `bit_or`, `bit_xor` and `bit_not` are total on `Int` (decision 446): they perform nothing and never overflow, under an empty row. `bit_not(12)` is `-13` (two's complement).
//~ OUTCOME value -12938592
fn main() -> Int {
    let a: Int = 12;
    let b: Int = 10;
    let x = bit_and(a, b);
    let y = bit_or(a, b);
    let z = bit_xor(a, b);
    let n = bit_not(a);
    x +% y *% 100 +% z *% 10000 +% n *% 1000000
}
