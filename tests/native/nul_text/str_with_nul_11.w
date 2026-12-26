// The trace, a halt's and an unwind's message, and `main`'s value, against the interpreter.
// Replaces tests/native/nul_text.rs `str_with_nul_differential`.
fn main() -> Option<Str> { Some<Str>("a\0b") }

//> outcome: value Some(..)
//> trace:
