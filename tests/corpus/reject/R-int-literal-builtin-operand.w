// corpus.md §5.W R-int-literal-builtin-operand ❌ R-IntLit
// An unsuffixed literal that is the other operand of a built-in takes the operand's width, so one out of that width's range (`256` beside a `u8`) is R-IntLit.
//~ ERROR R-IntLit @5
fn f[p: Panic](x: u8) -> u8 {
    add[p](x, 256)
}
fn main[p: Panic]() -> u8 { f[p](1) }
