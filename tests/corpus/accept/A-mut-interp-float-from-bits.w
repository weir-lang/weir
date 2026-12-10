// corpus.md §5.K.194 A-mut-interp-float-from-bits ✅ `ffrom_bits<F>` makes the `F` whose bits its `u32`/`u64` operand is, the inverse of `fto_bits` (decision 3886)
// `ffrom_bits<f32>(0x3f800000)` has bits `0x3f800000` again (1) and `ffrom_bits<f64>(0x4000000000000000)` is 2.0 (2). Value 3. (kills `src/interp/arith.rs:285:42: replace match guard *it == ft.bits_ty() with false` and `285:46: replace == with !=` in `float_op`, as of 5b904ecd)
//~ OUTCOME value 3
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let a = flag(fto_bits(ffrom_bits<f32>(1065353216u32)) == 1065353216u32, 1);
    let b = flag(ffrom_bits<f64>(4611686018427387904u64) == 2.0, 2);
    a +% b
}
