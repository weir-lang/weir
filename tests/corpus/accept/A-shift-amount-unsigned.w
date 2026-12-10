// corpus.md §5.W.15 A-shift-amount-unsigned ✅ W-Type, R-OverflowFact: a scalar shift's amount is its operand's type or any unsigned fixed-width type, as in Rust (decision 9422); `shl[p]` traps on an amount outside `0..bits` of the shifted type, a wide one too (`264u64` is no `8u8` once narrowed), and `shl_proved` reads the amount's own type's range, so `k < 8u64` proves it on a `u8`
// `1usize << 5u64` is 32, `256u16 >> 3u8` is 32, `1u8 << 7u64` under the fact is 128, `Int` shifted by a `u32` gives 40, and the wide amount is caught: 32 + 32 + 128 + 40 + 0.
//~ OUTCOME value 232
//~ TRACE wide, shift amount out of range
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0u8 }
}
fn main[p: Panic]() -> Int {
    let lg = 5u64;
    let a = shl[p](1usize, lg);
    let b = shr[p](256u16, 3u8);
    let k = 7u64;
    let c = if k < 8u64 { shl_proved(1u8, k) } else { 0u8 };
    let d = shl[p](5, 3u32);
    let e = with q = CatchPanic { event("wide"); shl[q](1u8, 264u64) };
    wrap<usize, Int>(a) +% from<u16, Int>(b) +% from<u8, Int>(c) +% d +% from<u8, Int>(e)
}
