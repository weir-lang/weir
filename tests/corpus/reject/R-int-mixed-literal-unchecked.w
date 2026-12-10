// corpus.md §5.K.33 R-int-mixed-literal-unchecked ❌ R-Linear: `l` is never consumed; unchecked, the unsuffixed literals beside `u8` operands stay `Int` and take the `u8` type
// (kills `src/interp/arith.rs:11:9: delete match arm (Value::Fixed(it, x), Value::Int(y)) in int_pair`, `src/interp/arith.rs:12:9: delete match arm (Value::Int(x), Value::Fixed(it, y)) in int_pair`) Without the checker no literal gets a width (R-IntLit), so `bit_and(6u8, 3)` and `bit_and(3, 6u8)` pair a `Fixed` with an `Int` on either side; without those arms the run is ill-formed before the linear monitor reports `l`.
//~ ERROR R-Linear @7
//~ UNCHECKED violation linear
struct L: linear {}
fn main() -> u8 {
    let l = L {};
    bit_and(6u8, 3) +% bit_and(3, 6u8)
}
