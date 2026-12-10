// corpus.md §5.W.24 R-bits-int-operand ❌ W-Type
// The `Bits` built-ins take fixed-width integers (or vectors of them), not `Int`, whose width is no part of its meaning, nor `Bool`; `rotate_left` takes its amount at the operand's type, as `shl` does (decision 3882).
//~ ERROR W-Type @8
//~ ERROR W-Type @9
//~ ERROR W-Type @10
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = count_ones(5);
    let b = leading_zeros(true);
    let c = rotate_left(1u32, 3u8);
    0
}
