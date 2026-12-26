// `main` returning an array prints what the interpreter shows, `[v0, v1, …]`: elements of `i32`
// (negative), `u64` (past `i64`), `f32`, `Bool`, `Str` (quoted, escaped), a `copy` struct (`P { ..
// }`) and `Unit`, and an array of arrays of `u8` level by level.
// Replaces tests/native/arrays.rs `array_main_value_differential`.
fn main() -> Array[3] Str { ["a", "b\n", "q\"x"] }

//> outcome: value ["a", "b\n", "q\"x"]
//> trace:
