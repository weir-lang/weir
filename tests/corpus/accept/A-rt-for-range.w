// corpus.md §5.E A-rt-for-range ✅ a counted `for` over a range performs no `diverge`, so `realtime` admits it
// The trip count is fixed at entry (W-For, R-NoAmbient clause 1); the bound is a parameter.
// --- shared setup ---
fn render(acc: &mut Int, n: Int) -> Unit within realtime {
    for i in 0..n {
        for j in 0..=i { *acc = *acc +% j }
    }
}
fn main() -> Int {
    let a: Int = 0;
    render(&mut a, 4);
    a
}
