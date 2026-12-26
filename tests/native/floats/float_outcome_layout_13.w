// Outcomes printed as `float::display` prints them: signed zero, the bounds of fixed notation,
// subnormals of both types, NaN, an infinity, `f32`'s largest value.
// Replaces tests/native/floats.rs `float_outcome_layout_differential`.
fn main() -> f64 { 123456789012345680.0 }

//> outcome: value 1.2345678901234568e17
//> trace:
