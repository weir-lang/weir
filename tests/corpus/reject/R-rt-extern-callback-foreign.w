// corpus.md §5.G R-rt-extern-callback-foreign ❌ R-Residual: a closure written in `realtime` code, which calls an undeclared extern, is handed to an extern with a declared row
// The closure is `rt`'s code wherever it runs (R-Residual clause 2), so its `foreign` is `rt`'s; the extern's row vouches only for code the extern's body writes. Unchecked, `effect-row` fires where the extern calls it (decision 4960).
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
extern "C" fn log_c(n: Int) -> Int { n }
extern "C" fn run_cb(f: fn() -> Int) -> Int with {} { f() }
fn rt() -> Int within realtime { run_cb(|| -> Int { log_c(1) }) }
fn main() -> Int { rt() }
