// corpus.md §5.J R-bound-names-include-prelude ❌ R-Residual: a function within `names only {}` writes through a capability of `Out`, a program effect including the prelude's `Stdout`
// `write` is charged as `Stdout`, the effect declaring it (W-Cap clause 9), and `names only {}` holds no op; the handler was made outside the call, so `effect-row` charges the op at the perform, through `bound::Bound::admits` (core.md §8.22). Under `realtime` (names any) the same write is admitted: `R-alias-include-prelude` no longer shows the names component.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
effect Out : Stdout { }
handler H for Out { tail write(s: Str) { () } tail write_bytes(b: &Slice u8) { () } tail try_write(b: &Slice u8) { Ok<Unit, Int>(()) } }
fn g[x: Out]() -> Int within names only {} { x.write("hi"); 1 }
fn main() -> Int { with x = H { g[x]() } }
