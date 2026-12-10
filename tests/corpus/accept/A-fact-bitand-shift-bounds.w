// corpus.md §5.W.1 A-fact-bitand-shift-bounds ✅ R-OverflowFact: a bitwise `and` with an operand at least `0` lies between `0` and that operand's upper bounds, and a right shift of a value at least `0` by at least `k` below its constant bound shifted by `k`, so `b[c & 31]`, `b[m & c]` under `m < 32`, a signed `x & 31` passed where `0 <= i < 32` is required, `digits[x >> 4]` and an index after a trapping shift are proved; a lossless `from` is its operand's value
// Clause 18 (decision 9590): `bit_and(c, 31usize)` lies in `0..=31` for any `c` (line 4), `bit_and(m, c)` below `m < 32` (line 5), `bit_and(x, 31i64)` in `0..=31` for a negative `x` too (line 7); `shr_proved(x, 4u8)` of a `u8` is at most `255 >> 4`, 15 (line 10), and `shr[p](h, 27u32)` of a `u32`, once it returns, at most 31 (line 12). R-EntryFact clause 7 reads each such argument by its bounds. Clause 18 also makes `from<u8, usize>(c)` the value `c`, so `c < 16u8` proves `j < 16` (line 15). Values 3, 3, 31, 99, 3, 5 and 0: 144.
//~ OUTCOME value 144
fn mask(b: &Array[32] u64, c: usize) -> u64 { array_get(b, bit_and(c, 31usize)) }
fn masked_by(b: &Array[32] u64, c: usize, m: usize) -> u64 requires m < 32 { array_get(b, bit_and(m, c)) }
fn need(i: i64) -> i64 requires 0 <= i, i < 32 { i }
fn signed(x: i64) -> i64 { need(bit_and(x, 31i64)) }
fn hex(x: u8) -> u8 {
    let digits = b"0123456789abcdef";
    byte_at(digits, from<u8, usize>(shr_proved(x, 4u8)))
}
fn top[p: Panic](b: &Array[32] u64, h: u32) -> u64 { array_get(b, from<u32, usize>(shr[p](h, 27u32))) }
fn digit(t: &Array[16] u64, c: u8) -> u64 {
    let j = from<u8, usize>(c);
    if c < 16u8 { array_get(t, j) } else { 0u64 }
}
fn main[p: Panic]() -> u64 {
    let b = array_repeat(3u64, 32usize);
    let t = array_repeat(5u64, 16usize);
    mask(&b, 40usize) +% masked_by(&b, 1000usize, 7usize) +% wrap<i64, u64>(signed(sub_proved(0i64, 1i64)))
        +% from<u8, u64>(hex(200u8)) +% top[p](&b, 4294967295u32) +% digit(&t, 15u8) +% digit(&t, 200u8)
}
