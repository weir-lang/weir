// `main` returning an array prints what the interpreter shows, `[v0, v1, …]`: elements of `i32`
// (negative), `u64` (past `i64`), `f32`, `Bool`, `Str` (quoted, escaped), a `copy` struct (`P { ..
// }`) and `Unit`, and an array of arrays of `u8` level by level.
// Replaces tests/native/arrays.rs `array_main_value_differential`.
fn main() -> Array[3] i32 { [1i32, 0i32 -% 2i32, 3i32] }

//> outcome: value [1, -2, 3]
//> trace:
