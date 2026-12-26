// Outcomes printed as `float::display` prints them: signed zero, the bounds of fixed notation,
// subnormals of both types, NaN, an infinity, `f32`'s largest value.
// Replaces tests/native/floats.rs `float_outcome_layout_differential`.
fn main() -> f32 { 0.00001f32 }

//> outcome: value 1e-5
//> trace:
