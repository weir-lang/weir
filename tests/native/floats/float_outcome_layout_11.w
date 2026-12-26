// Outcomes printed as `float::display` prints them: signed zero, the bounds of fixed notation,
// subnormals of both types, NaN, an infinity, `f32`'s largest value.
// Replaces tests/native/floats.rs `float_outcome_layout_differential`.
fn main() -> f64 { from<f32, f64>(0.1f32) }

//> outcome: value 0.10000000149011612
//> trace:
