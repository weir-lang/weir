// corpus.md §5.E R-rt-callback-recursive ❌ R-Residual: a closure passed to a `realtime` function calls a recursive function
// The call into a recursive call-graph component performs `diverge` in the closure (R-Conform
// clause 7), so its residual holds `diverge` (R-Residual clause 2).
//~ ERROR R-Residual @10
// --- shared setup ---
fn spin(x: Int) -> Int { if x == 0 { 0 } else { spin(x) } }
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main() -> Int {
    let a: Int = 1;
    render(&mut a, |x: Int| -> Int { spin(x) });
    a
}
