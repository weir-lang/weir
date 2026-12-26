// The trace, a halt's and an unwind's message, and `main`'s value, against the interpreter.
// Replaces tests/native/nul_text.rs `str_with_nul_differential`.
fn main() -> Str { "a\0b\n\"q\"\\é\t\u{7f}" }

//> outcome: value "a\0b\n\"q\"\\é\t\u{7f}"
//> trace:
