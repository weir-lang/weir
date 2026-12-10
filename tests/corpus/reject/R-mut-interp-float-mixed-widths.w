// corpus.md §5.K.194 R-mut-interp-float-mixed-widths ❌ W-Type: `fadd` of an `f64` and an `f32`: a float built-in's operands are of one float type; unchecked, the interpreter finds the operands ill-formed (decision 3886)
// (kills `src/interp/arith.rs:293:43: replace match guard ft.is_none_or(|f| f == *t) with true in M<'a, 'p, 't>::float_op`, as of 5b904ecd)
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main() -> Int {
    let x = fadd(1.0, 2.0f32);
    0
}
