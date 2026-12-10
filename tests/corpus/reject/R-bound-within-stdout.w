// corpus.md §5.J R-bound-within-stdout ❌ R-BoundSupply: a `within realtime { … }` block writes through the root `Stdout`
// The block is checked as a call of a local function within `realtime`: the capability it uses from outside, `o`, is handed to it, and the root `Stdout`'s clause row `{io, block}` is outside `ground {halt}` (R-BoundSupply). Unchecked, `effect-row` charges the write to the block's frame.
//~ ERROR R-BoundSupply @6
//~ UNCHECKED violation effect-row
fn main[o: Stdout]() -> Int {
    within realtime {
        o.write("x");
        1
    }
}
