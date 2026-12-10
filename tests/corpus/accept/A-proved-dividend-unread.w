// corpus.md §5.W.1 A-proved-dividend-unread ✅ R-OverflowFact: a divisor the facts keep from `0` and `-1` needs nothing of its dividend, and a shift nothing of what it moves, so a call's result or a wrapping sum divides by a literal, a negative literal or a `const` (decision 8780)
// Clause 13 reads a dividend only to rule out `MIN / -1` and a shift's left operand never, so no `let` is needed: `rem_proved(g(3), 11)` still bounds `i` by 10, which `add_proved(i, 4294967285)` needs; `div_proved(lo + hi, 2)` divides a two-variable sum; `shr_proved` reads `rem_proved(g(4), 8)`'s bounds, 0 to 7. Value 362669306.
//~ OUTCOME value 362669306
const K: u32 = 7u32;
fn g(a: u32) -> u32 { a *% 2654435761u32 }
fn h(a: i32) -> i32 { a +% 1i32 }
fn mid(lo: u32, hi: u32) -> u32 {
    if hi <= 100u32 { if lo <= 100u32 { div_proved(add_proved(lo, hi), 2u32) } else { 0u32 } } else { 0u32 }
}
fn main() -> u32 {
    let i = rem_proved(g(3u32), 11u32);
    let j = add_proved(i, 4294967285u32);
    let b = div_proved(g(5u32) +% 5u32, 2u32);
    let c = div_proved(h(40i32) +% 5i32, sub_proved(0i32, 3i32));
    let d = div_proved(g(9u32), K);
    let e = shl_proved(g(1u32), 3u32);
    let f = shr_proved(g(2u32), rem_proved(g(4u32), 8u32));
    j +% b +% wrap<i32, u32>(c) +% d +% e +% f +% mid(40u32, 61u32)
}
//| const K: u32 = 7;
//| fn g(a: u32) -> u32 { a *% 2654435761 }
//| fn h(a: i32) -> i32 { a +% 1 }
//| fn mid(lo: u32, hi: u32) -> u32 {
//|     if hi <= 100 && lo <= 100 { (lo + hi) / 2 } else { 0 }
//| }
//| fn main() -> u32 {
//|     let i = g(3) % 11;
//|     let j = i + 4294967285;
//|     let b = (g(5) +% 5) / 2;
//|     let c = (h(40) +% 5) / -3;
//|     let d = g(9) / K;
//|     let e = g(1) << 3;
//|     let f = g(2) >> (g(4) % 8);
//|     j +% b +% c.wrap::<u32>() +% d +% e +% f +% mid(40, 61)
//| }
