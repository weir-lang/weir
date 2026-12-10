// corpus.md §5.J R-bound-root-main-panic ❌ R-BoundSupply: `main` runs within `realtime` panics on the root `Panic`
// The root `Panic`'s clause row `{heap, block, io, halt}` (it formats on the heap and writes to stderr before halting) is outside `realtime`'s `ground {halt}`: a `realtime` entry is given a failsafe `Panic` by installing one (`RtFailsafe`), never the root's. Unchecked, `effect-row` fires at the panic (BoundHunt m03).
//~ ERROR R-BoundSupply @5
//~ UNCHECKED violation effect-row
fn main[p: Panic]() -> Int within realtime { p.panic("boom") }
