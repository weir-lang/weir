// corpus.md §5.J R-alias-supply-root-row ❌ R-BoundSupply: the root `Panic`, whose clause row is `{Alloc, Fatal, Stderr}`, is supplied to a `realtime` function that panics
// As R-rt-root-panic, on the path that panics: the root's clause formats and writes the message inside `cb`. Unchecked, `effect-row` fires at the `panic`, on the root row's `Alloc`.
//~ ERROR R-BoundSupply @6
//~ UNCHECKED violation effect-row
fn cb[p: Panic](x: Int) -> Int within realtime { if x > 7 { p.panic("oob") } else { x } }
fn main[p: Panic]() -> Int { cb[p](9) }
