// corpus.md §5.W.27 R-link-c-unwind ❌ W-Link: only `extern "C"` links a symbol: a `"C-unwind"` symbol's unwinding would need landing pads native code does not have
//~ ERROR W-Link @3
extern "C-unwind" fn c_abs(x: i32) -> i32 with {} link "abs" { x }
fn main() -> Int { from<i32, Int>(c_abs(3i32)) }
