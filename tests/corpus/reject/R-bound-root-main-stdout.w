// corpus.md §5.J R-bound-root-main-stdout ❌ R-BoundSupply: `main` runs within `realtime` writes to the root `Stdout` the root supplies it
// The root `Stdout`'s clause row `{io, block}` is outside `ground {halt}`; the root, `main`'s caller, hands it (R-BoundSupply), as `R-bound-root-stdout-ground` hands it to a limited callee. Unchecked, `effect-row` fires at the write (BoundHunt m02).
//~ ERROR R-BoundSupply @5
//~ UNCHECKED violation effect-row
fn main[out: Stdout]() -> Unit within realtime { out.write("hi\n") }
