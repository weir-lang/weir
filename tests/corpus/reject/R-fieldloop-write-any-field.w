// corpus.md §5.W.17 R-fieldloop-write-any-field ❌ R-OverflowFact

// `&mut c.[f]` may write any field of `c` (W-FieldLoop clause 4), so the fact `c.n < 10` from the guard is forgotten in the loop and `add_proved(c.n, 1usize)` is no longer proved. Static only.
// --- shared setup ---
struct Cnt: forget copy { n: usize, m: usize }
// --- case ---
//~ ERROR R-OverflowFact @12
fn main() -> usize {
    let c = Cnt { n: 3usize, m: 0usize };
    if c.n < 10usize {
        comptime for f in fields<Cnt>() { let r = &mut c.[f]; () };
        add_proved(c.n, 1usize)
    } else { 0usize }
}
