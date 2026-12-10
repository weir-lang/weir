// corpus.md §5.U A-for-exits ✅ `break` and `continue` in counted loops, labelled and inclusive up to the type's maximum
// An inclusive loop ends at its bound without stepping past it (W-For clause 2), so `..=255u8`
// runs six times; `continue 'o` re-enters the outer loop at its next value.
// --- shared setup ---
fn main() -> Int {
    let n: Int = 0;
    for k in 250u8..=255u8 { n = n +% 1 };
    for 'o i in 0..5 {
        for j in 0..5 {
            if j == 2 { continue 'o } else { () };
            if i == 4 { break 'o } else { () };
            n = n +% 10
        }
    };
    for i in 3..3 { n = n +% 1000 };
    n
}
