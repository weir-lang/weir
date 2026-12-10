// corpus.md §5.K.194 R-mut-interp-float-from-bits-width ❌ W-Type: `ffrom_bits<f64>` of a `u32`: an `f64`'s bits are a `u64`; unchecked, the interpreter finds the operand ill-formed (decision 3886)
// (kills `src/interp/arith.rs:285:42: replace match guard *it == ft.bits_ty() with true in M<'a, 'p, 't>::float_op`, as of 5b904ecd)
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int {
    let x = ffrom_bits<f64>(1065353216u32);
    0
}
