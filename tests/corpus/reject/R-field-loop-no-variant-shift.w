// corpus.md §5.K.149 R-field-loop-no-variant-shift ❌ R-OverflowFact: a variant loop over `Void` runs no iteration, so the body's `n < 64` does not hold after it
// The field-loop form of R-for-empty-range-shift: the loop ended on its back edge's facts, which the body's `if 64 <= n { return 0 }` left at `n <= 63`, but `Void` has no variant (decision 1480).
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
fn g<T: reflect>(n: Int) -> Int {
    if 0 <= n {
        comptime for v in variants<T>() { if 64 <= n { return 0 } else { () } };
        shl_proved(1, n)
    } else { 0 }
}
enum Void: forget {}
fn main() -> Int { g<Void>(64) }
