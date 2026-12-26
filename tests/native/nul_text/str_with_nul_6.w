// The trace, a halt's and an unwind's message, and `main`'s value, against the interpreter.
// Replaces tests/native/nul_text.rs `str_with_nul_differential`.
fn main[p: Panic]() -> Int { expect<Int>[p](None<Int>(), "m\0n") }
