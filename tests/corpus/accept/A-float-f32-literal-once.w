// corpus.md §5.W.21 A-float-f32-literal-once ✅ an `f32` literal rounds from its decimal once: `1.0000000596046448f32`, just above the midpoint of `1` and the next `f32`, is that next `f32`
// Rounded through `f64` first, the digits would land on the midpoint `1 + 2^-24` and round to even, `1.0`; rounded once they give `1 + 2^-23` (bits `0x3f800001`, 1). An unsuffixed literal an `f32` is expected for rounds the same way (2), and `16777217.0` as `f32` is `16777216.0` (4). Value 7 (systems.md §1.7, decision 3863).
//~ OUTCOME value 7
fn flag(b: Bool, k: Int) -> Int { if b { k } else { 0 } }
fn main() -> Int {
    let x: f32 = 1.0000000596046448;
    let a = flag(fto_bits(1.0000000596046448f32) == 1065353217u32, 1);
    let b = flag(fto_bits(x) == 1065353217u32, 2);
    let c = flag(fadd(16777217.0f32, 0.0) == 16777216.0, 4);
    a +% b +% c
}
//| let x: f32 = 1.0000000596046448;
//| let c = flag(16777217.0f32 + 0.0 == 16777216.0, 4);
