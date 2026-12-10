// corpus.md §5.W.15 A-shift-proved-call-operand ✅ R-OverflowFact: a scalar `shl_proved` reads only its amount, so a call's result shifts as a vector does (decision 8780; was R-shift-proved-call-operand, refused under decision 446)
// Clause 13 needs only `0 <= n <= bits - 1` of a shift, so the shifted operand need not be a value of the fragment, scalar or vector (decision 7424). `7 << 1` is 14.
//~ OUTCOME value 14
fn seven() -> u8 { 7u8 }
fn main() -> Int {
    from<u8, Int>(shl_proved(seven(), 1u8))
}
