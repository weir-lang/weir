// The trace, a halt's and an unwind's message, and `main`'s value, against the interpreter.
// Replaces tests/native/nul_text.rs `str_with_nul_differential`.
fn main[e: Stderr]() -> Int { e.write("a\0b\nq\n"); e.write("\0"); e.write_bytes(b"x\0y"); 1 }
