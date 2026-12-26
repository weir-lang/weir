// The trace, a halt's and an unwind's message, and `main`'s value, against the interpreter.
// Replaces tests/native/nul_text.rs `str_with_nul_differential`.
fn main[p: Panic]() -> Int { panic_detail[p]("m\0n", b"x\0y\xff\n\"") }
