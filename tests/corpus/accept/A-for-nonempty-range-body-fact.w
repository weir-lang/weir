// corpus.md §5.K.149 A-for-nonempty-range-body-fact ✅ R-OverflowFact × W-For: R-for-empty-range-shift's neighbour: `0..5` is not empty, so the body's `n < 64` holds after the loop
// The path that runs no iteration has `5 <= 0`, a contradiction, so the loop's exit is its back edge's facts (decision 1480). Value 1 << 6 = 64.
//~ OUTCOME value 64
pub fn scale(a: Int, n: Int) -> Int {
    if 0 <= n {
        for k in 0..5 { if 64 <= n { return 0 } else { () } };
        shl_proved(a, n)
    } else { 0 }
}
fn main() -> Int { scale(1, 6) }
