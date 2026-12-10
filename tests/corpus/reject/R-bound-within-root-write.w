// corpus.md §5.J R-bound-within-root-write ❌ R-Residual: a `within names only {}` block writes to the root `Stdout`
// `within B { … }` is checked as a call of a local function within `B` (R-Residual), and the monitor pushes a limited frame for the block's extent (`K::Within`): the root instance was made outside it, so its `write`, charged `Stdout`, is outside `names only {}` and `effect-row` fires (core.md §8.22).
//~ ERROR R-Residual @5
//~ UNCHECKED violation effect-row
fn main[s: Stdout]() -> Unit { within names only {} { s.write("x\n") } }
