// corpus.md §5.K.17 R-rt-panic-is-fatal-supplied ❌ R-BoundSupply: code within `realtime` is given the prelude's `PanicIsFatal`, whose clause formats and writes (R-BoundSupply)
//~ ERROR R-BoundSupply @5
//~ UNCHECKED violation effect-row
fn g[c: Panic](r: Int) -> Int within realtime { c.panic("x") }
fn main[s: Fatal]() -> Int { with c = PanicIsFatal[s] { g[c](2) } }
