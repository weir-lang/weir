// corpus.md §5.J R-alias-root-panic-closed ❌ R-BoundSupply: the root `Panic` handed to a function within `{ Panic, Fatal, Alloc, Stderr }`, whose clause blocks through the heap and stderr
// The root `Panic` reports through the root `Fatal`, which formats on the heap and writes to stderr, each of which blocks, so its row is `{Alloc, block, Fatal, Stderr}`, closed over the rows of the root handlers it names (`prelude::ROOT`, asserted by `root_rows_are_closed`; decision 5425). Before, it omitted `block`, and checker and monitor, reading the same row, both admitted the panic.
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
limit pf = names only {Panic, Fatal, Alloc, Stderr} ground {};
fn a[p: Panic](x: Int) -> Int within pf { if x > 3 { p.panic("big") } else { x } }
fn main[p: Panic]() -> Int { a[p](5) }
