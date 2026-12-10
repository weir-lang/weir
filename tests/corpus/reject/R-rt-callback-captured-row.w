// corpus.md §5.E R-rt-callback-captured-row ❌ R-BoundSupply: a closure passed to a `realtime` function panics through a handler whose clause row allocates
// `Panic` is in `realtime`, but the root's panic handler formats and allocates: a closure
// carries the capabilities it captures into the call, each with a clause row inside the
// alias as a supplied one must (R-BoundSupply clause 2; R-Residual before decision 5060).
//~ ERROR R-BoundSupply @10
// --- shared setup ---
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main[p: Panic]() -> Int {
    let a: Int = 1;
    render(&mut a, |x: Int| -> Int { if x < 0 { p.panic("negative") } else { x } });
    a
}
