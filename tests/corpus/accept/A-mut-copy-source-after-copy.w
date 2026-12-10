// corpus.md §5.S.7 A-mut-copy-source-after-copy ✅ value 4: `let b = a`, written through `b`, then `a` used again after `b`'s last use: the source outlives its reborrow, as in Rust (decision 7940)
// The write through `a` ends the copy's loan, which nothing uses after.
//~ OUTCOME value 4
fn main() -> Int {
    let n = 1;
    let a = &mut n;
    let b = a;
    *b = 3;
    *a = *a +% 1;
    *a
}
