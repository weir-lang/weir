// corpus.md §5.E R-rt-callback-loop ❌ R-Residual: a closure passed to a `realtime` function may loop forever
// Its `diverge` is the closure's residual, which `realtime` excludes (R-Residual clause 2).
//~ ERROR R-Residual @10
// --- shared setup ---
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main() -> Int {
    let a: Int = 1;
    render(&mut a, |x: Int| -> Int {
        let y: Int = x;
        loop { if y < 1 { break } else { y = y -% 0 } };
        y
    });
    a
}
