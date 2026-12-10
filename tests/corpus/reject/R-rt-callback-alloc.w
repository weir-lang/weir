// corpus.md §5.E R-rt-callback-alloc ❌ R-BoundSupply: a closure passed to a `realtime` function allocates through the root `Alloc`
// The closure runs inside `render`, but its effects are charged where it is written: R-Residual
// clause 2 limits it to running within `realtime` at the call (review advrev2 CostModel finding 1). `realtime`'s
// names admit `alloc`; the root `Alloc` it captures has clause row `{heap, block, halt}`, which
// R-BoundSupply clause 2 holds at the closure.
//~ ERROR R-BoundSupply @13
//~ UNCHECKED violation effect-row
// --- shared setup ---
struct V: forget { x: Int }
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main[Alloc: Alloc]() -> Int {
    let a: Int = 1;
    render(&mut a, |x: Int| -> Int {
        let b = new[Alloc] V { x: x };
        let r = b.x;
        forget b;
        r
    });
    a
}
