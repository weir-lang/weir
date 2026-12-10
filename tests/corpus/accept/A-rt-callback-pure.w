// corpus.md §5.E A-rt-callback-pure ✅ a closure that only computes passes `realtime`
// Its residual is empty, inside `realtime` (R-Residual clause 2).
// --- shared setup ---
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main() -> Int {
    let a: Int = 1;
    render(&mut a, |x: Int| -> Int { x +% 1 });
    a
}
