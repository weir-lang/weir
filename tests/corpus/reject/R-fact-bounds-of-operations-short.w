// corpus.md §5.W.1 R-fact-bounds-of-operations-short ❌ R-OverflowFact: the bounds of a sum or difference reach only as far as its operands' bounds
// A-fact-bounds-of-operations' neighbours, each with one bound too weak: `a <= 200` lets `a + b` reach `300` (line 9); `k + 9 <= n` lets `(n - w) - k` reach `-1` (line 10); without `w > 0`, `(n - w) + 1` may be `256` (line 12) and `x` may be `n + 1`, so `n - x` may be `-1` (line 13); without `b <= a`, nothing bounds the remainder below, so `x - 120` may be `-129` (line 17). Unchecked, `two(200, 100)` overflows: `fact`.
//~ ERROR R-OverflowFact @9
//~ ERROR R-OverflowFact @10
//~ ERROR R-OverflowFact @12
//~ ERROR R-OverflowFact @13
//~ ERROR R-OverflowFact @17
//~ UNCHECKED violation fact
fn two(a: u8, b: u8) -> u8 requires a <= 200u8, b <= 100u8 { add_proved(a, b) }
fn three(n: u8, w: u8, k: u8) -> u8 requires w <= 10u8, 10u8 <= n, k + 9u8 <= n { sub_proved(sub_proved(n, w), k) }
fn bound(n: u8, w: u8) -> u8 requires w <= n {
    let x = add_proved(sub_proved(n, w), 1u8);
    sub_proved(n, x)
}
fn rem_of[p: Panic](a: i8, b: i8) -> i8 {
    let x = rem[p](sub[p](a, b), 10i8);
    sub_proved(x, 120i8)
}
fn main() -> u8 { two(200u8, 100u8) }
