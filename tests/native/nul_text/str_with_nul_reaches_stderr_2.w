// A plain binary's standard error: the bytes a program writes, then its halt's or unwind's line.
// Replaces tests/native/nul_text.rs `str_with_nul_reaches_stderr`.
fn main[t: Throw]() -> Int { t.throw("a\0b") }

//> outcome: unwind "a\0b"
//> trace:
