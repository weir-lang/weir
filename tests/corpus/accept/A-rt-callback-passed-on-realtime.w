// corpus.md §5.E A-rt-callback-passed-on-realtime ✅ a `realtime` function passes its callback parameter on to another
// `relay` runs within `realtime` itself, so its callers' closures were checked against it
// (R-Residual clause 3).
// --- shared setup ---
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn relay(acc: &mut Int, g: fn(Int) -> Int) -> Unit within realtime { render(acc, g) }
fn main() -> Int {
    let a: Int = 1;
    relay(&mut a, |x: Int| -> Int { x +% 2 });
    a
}
