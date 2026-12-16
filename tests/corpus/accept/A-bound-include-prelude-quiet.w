// corpus.md §5.J A-bound-include-prelude-quiet ✅ a function within `realtime` writes through a capability of `Out`, a program effect including the prelude's `Stdout`, whose handler is quiet
// An op is charged as the effect declaring it, `Stdout` for `write` (W-Cap clause 9; decision 5424), which `realtime`'s open names admit; the quiet `H`'s clause row is `{}`, within `realtime` (R-BoundSupply). Rejected as R-alias-include-prelude until clause 5 went: the alias named no `Stdout` (decision 5507).
//~ OUTCOME value 1
effect Out : Stdout { }
handler H for Out { tail write(s: Str) { () } tail write_bytes(b: &Slice u8) { () } tail try_write(b: &Slice u8) { Ok<Unit, Int>(()) } }
fn g[x: Out]() -> Int within realtime { x.write("hi"); 1 }
fn main() -> Int { with x = H { g[x]() } }
