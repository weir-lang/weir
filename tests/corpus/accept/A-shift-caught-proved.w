// corpus.md §5.W.15 A-shift-caught-proved ✅ R-PanicSite, R-OverflowFact
// `shl[p]` and `shr[p]` trap when the amount is outside `0..64` (decision 446): under `CatchPanic` the trap raises `shift amount out of range`, which the handler turns into `0`. `shr` is arithmetic on `Int`, so `-8 >> 1` is `-4`. `shl_proved` needs `0 <= n` and `n < 64` established by a dominating `if`; there `1 << 3` is `8`.
//~ OUTCOME value 4
//~ TRACE wide, shift amount out of range
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0 }
}
fn main[pn: Panic]() -> Int {
    let a = with p = CatchPanic { event("wide"); shl[p](1, 64) };
    let b = shr[pn](0 -% 8, 1);
    let n: Int = 3;
    let c = if 0 <= n { if n < 64 { shl_proved(1, n) } else { 0 } } else { 0 };
    a +% b +% c
}
