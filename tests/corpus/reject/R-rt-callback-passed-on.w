// corpus.md §5.E R-rt-callback-passed-on ❌ R-Residual: a callback parameter is passed to a `realtime` function from one within nothing
// `relay`'s callers' closures were never checked against `realtime` (R-Residual clause 3).
//~ ERROR R-Residual @6
// --- shared setup ---
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn relay(acc: &mut Int, g: fn(Int) -> Int) -> Unit { render(acc, g) }
fn main() -> Int {
    let a: Int = 1;
    relay(&mut a, |x: Int| -> Int { x +% 1 });
    a
}
