// corpus.md §5.K.27 A-overflow-block-operand ✅ R-OverflowFact
// A block operand `{ i }` is the affine term `i`, so the fact `i < MAX` gates `add_proved({ i }, 1u32)`; the result is 4.
//~ OUTCOME value 4
fn f(i: u32) -> u32 {
    if i < 4294967295u32 { add_proved({ i }, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    f(3u32)
}
