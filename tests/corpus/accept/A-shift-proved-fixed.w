// corpus.md §5.W.15 A-shift-proved-fixed ✅ R-OverflowFact
// `shl_proved` on `u8` needs `0 <= n` and `n < 8`, on `usize` `0 <= n` and `n < 32` (the shift bound of `isize`/`usize`, systems.md §1.1), each established by a dominating `if`: `1u8 << 3` is `8` and `1usize << 31` is `2147483648`.
//~ OUTCOME value 11
fn main() -> Int {
    let a = 1u8;
    let n = 3u8;
    let c = if 0u8 <= n { if n < 8u8 { shl_proved(a, n) } else { 0u8 } } else { 0u8 };
    let s = 31usize;
    let d = if 0usize <= s { if s < 32usize { shl_proved(1usize, s) } else { 0usize } } else { 0usize };
    let r = if c == 8u8 { 1 } else { 0 };
    let q = if d == 2147483648usize { 10 } else { 0 };
    r +% q
}
