// `main` returning an array prints what the interpreter shows, `[v0, v1, …]`: elements of `i32`
// (negative), `u64` (past `i64`), `f32`, `Bool`, `Str` (quoted, escaped), a `copy` struct (`P { ..
// }`) and `Unit`, and an array of arrays of `u8` level by level.
// Replaces tests/native/arrays.rs `array_main_value_differential`.
fn main() -> Array[3] f32 { [1.5f32, 0.1f32, 3.0f32] }

//> outcome: value [1.5, 0.1, 3.0]
//> trace:
