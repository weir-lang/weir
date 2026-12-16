// corpus.md §5.J A-alias-include-prelude-named ✅ an alias naming `Out`, a program effect including `Stdout`, admits a write through a quiet `Out` handler
// `write` is charged as `Stdout`, the effect declaring it, which `Out` includes, so an alias naming `Out` admits it (`bound::Bound::admits`, by inclusion) in the checker and in `effect-row` alike (decision 5424).
//~ OUTCOME value 1
effect Out : Stdout { }
handler H for Out { tail write(s: Str) { () } tail write_bytes(b: &Slice u8) { () } tail try_write(b: &Slice u8) { Ok<Unit, Int>(()) } }
limit out = names only {Out} ground {};
fn g[x: Out]() -> Int within out { x.write("hi"); 1 }
fn main() -> Int { with x = H { g[x]() } }
