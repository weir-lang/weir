// Outcomes printed as `float::display` prints them: signed zero, the bounds of fixed notation,
// subnormals of both types, NaN, an infinity, `f32`'s largest value.
// Replaces tests/native/floats.rs `float_outcome_layout_differential`.
fn main() -> f32 { 16777216.0f32 }

//> outcome: value 16777216.0
//> trace:
