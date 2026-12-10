// corpus.md §5.W.16 R-const-fn-crosses ❌ R-Comptime

// A `const fn`'s body is a compile-time root of its package whether or not a `const` calls it: `sep` names std's unmarked `is_separator`, and `logged` an `extern`, which no compile-time code runs; each is R-Comptime at the call. `plain`, unmarked, may do both: only what a root reaches is judged (R-Comptime clause 8, decision 92).
// --- shared setup ---
use std::path::{is_separator};
// --- case ---
extern "C" fn log_c(n: Int) -> Int { n }
//~ ERROR R-Comptime @10
//~ ERROR R-Comptime @11
const fn sep() -> Bool { is_separator(47u8) }
const fn logged(n: Int) -> Int { log_c(n) }
fn plain() -> Int { if is_separator(47u8) { log_c(1) } else { 0 } }
fn main() -> Int { plain() }
//| extern "C" fn log_c(n: i64) -> i64 { n }
//| const fn sep() -> Bool { is_separator(b'/') }
//| const fn logged(n: i64) -> i64 { log_c(n) }
//| fn plain() -> i64 { if is_separator(b'/') { log_c(1) } else { 0 } }
//| fn main() -> i64 { plain() }
