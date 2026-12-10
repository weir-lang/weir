// corpus.md §5.W.16 R-const-fn-main-extern ❌ R-Comptime

// A program whose every function is a `const fn`, `main` among them, and which has no `const`: `main`'s body is still a compile-time root of its package, and the `extern` it names is R-Comptime at the call (R-Comptime clause 9, decision 92). Static only.
// --- case ---
extern "C" fn log_c(n: Int) -> Int { n }
//~ ERROR R-Comptime @7
const fn main() -> Int { log_c(1) }
