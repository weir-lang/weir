// A `const` NaN of each type, a constant LLVM must parse as one (an `f32` NaN's bits are written as
// a `double`'s).
// Replaces tests/native/floats.rs `float_const_nan_differential`.
const N: f32 = fdiv(0.0f32, 0.0f32);
const M: f64 = fdiv(0.0, 0.0);
fn main() -> Int { if fis_nan(N) { if fis_nan(M) { 3 } else { 1 } } else { 0 } }

//> outcome: value 3
//> trace:
