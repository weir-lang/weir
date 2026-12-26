// The trace, a halt's and an unwind's message, and `main`'s value, against the interpreter.
// Replaces tests/native/nul_text.rs `str_with_nul_differential`.
fn main[t: Throw]() -> Int { t.throw("a\0b\n\"é\\") }

//> outcome: unwind "a\0b\n\"é\\"
//> trace:
