// A plain binary's standard error: the bytes a program writes, then its halt's or unwind's line.
// Replaces tests/native/nul_text.rs `str_with_nul_reaches_stderr`.
fn main[e: Stderr]() -> Int { e.write("a\0b\n"); 1 }
