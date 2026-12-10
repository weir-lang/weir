// corpus.md §5.K.68 A-dead-if-branches-kernel ✅ W-Type: after a `panic`, an `if` whose branches are `0` and `()`: both are blocks on a dead path, of type `!`
// A block whose path is dead at its end has type `!` (W-Type clause 11). `weir kernel` exported a lone-tail block `{ e }` as `e`, which the model typed as `e`, so it reported W-Type here; it now exports `(); e`, a `;` chain, which the model types `!` on a dead path as weir does (decision 746).
//~ OUTCOME halt "stop"
fn main[p: Panic]() -> Int {
    let y = p.panic("stop");
    let z = if coin() { 0 } else { () };
    0
}
