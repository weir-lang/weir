// corpus.md §5.W A-lit-builtin-operand ✅ R-IntLit, R-PanicSite
// The unsuffixed literal that is the other operand of a panicking built-in takes the operand's width: `add[p](x, 1)` on a `u16` is a `u16` addition, so comparing its result with `5u16` holds (value 1). `rem[p](x, 3)` on the same `u16` is `1`. Under the Int reading of the literal the run ends ill-formed.
//~ OUTCOME value 1
fn f[p: Panic](x: u16) -> Int {
    let y = add[p](x, 1);
    let r = rem[p](x, 3);
    if y == 5u16 { if r == 1u16 { 1 } else { 0 } } else { 0 }
}
fn main[p: Panic]() -> Int { f[p](4) }
