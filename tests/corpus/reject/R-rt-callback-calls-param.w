// corpus.md §5.E R-rt-callback-calls-param ❌ R-Residual: a closure passed to a `realtime` function calls a callback parameter of an unlimited caller
// The closure runs `g`, whose caller's closure nothing limits (R-Residual clause 3).
//~ ERROR R-Residual @6
// --- shared setup ---
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn relay(acc: &mut Int, g: fn(Int) -> Int) -> Unit { render(acc, |x: Int| -> Int { g(x) }) }
fn main() -> Int {
    let a: Int = 1;
    relay(&mut a, |x: Int| -> Int { x +% 1 });
    a
}
