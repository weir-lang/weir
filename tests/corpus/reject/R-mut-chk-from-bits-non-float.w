// corpus.md §5.K.194 R-mut-chk-from-bits-non-float ❌ W-Type: `ffrom_bits<F>` makes a float type `F`; `ffrom_bits<i32>` names an integer type (decision 3886)
// Kills the deleted `[(t, s)]` arm of `check_float_op`'s `ffrom_bits` target, which left a non-float target unreported. Static only (systems.md §1.7).
//~ ERROR W-Type @5
fn main() -> Int {
    let x = ffrom_bits<i32>(5u32);
    0
}
