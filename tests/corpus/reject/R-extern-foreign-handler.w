// corpus.md §5.G R-extern-foreign-handler ❌ R-BoundSupply, R-UnusedCap: a handler whose clause runs an undeclared extern is supplied to a `realtime` function
// The clause may run foreign code, so the handler's clause row has `foreign` (R-NoAmbient
// clause 1), which `realtime` excludes (R-BoundSupply).
//~ ERROR R-BoundSupply @15
//~ ERROR R-UnusedCap @14
// --- shared setup ---
extern "C" fn log_it(x: Int) -> Int { x }
handler Noisy[p: Process] for Panic {
    terminal panic(m: Str) {
        log_it(1);
        p.abort()
    }
}
fn render[q: Panic](x: Int) -> Int within realtime { x }
fn main[p: Process]() -> Int { with q = Noisy[p] { render[q](1) } }
