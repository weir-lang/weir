// corpus.md §5.J R-bound-root-stdout-ground ❌ R-BoundSupply: the root `Stdout` handed to a function within `realtime`
// `realtime`'s names are open, so `log` may declare `o: Stdout`; the root `Stdout` supplied for it has clause row `{io, block}` (effect-bounds.md §4.4), which `ground {halt}` excludes, so it is rejected by its behaviour rather than by its name (R-BoundSupply). Unchecked, `effect-row` charges the root's row at the write.
//~ ERROR R-BoundSupply @6
//~ UNCHECKED violation effect-row
fn log[o: Stdout]() -> Int within realtime { o.write("x"); 1 }
fn main[o: Stdout]() -> Int { log[o]() }
