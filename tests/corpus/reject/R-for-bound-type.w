// corpus.md §5.U R-for-bound-type ❌ W-Type: a counted `for` over a `Bool` bound
// A bound is an integer, and both have one type (W-For clause 1).
//~ ERROR W-Type @7
//~ ERROR W-Type @8
// --- shared setup ---
fn main() -> Int {
    for i in true..false { () };
    for j in 0u8..3usize { () };
    0
}
