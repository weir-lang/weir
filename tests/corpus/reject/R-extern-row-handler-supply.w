// corpus.md §5.G R-extern-row-handler-supply ❌ R-BoundSupply, R-UnusedCap: a handler whose clause calls a helper that calls an extern with declared row `{ block }` is supplied to a `realtime` function (decision 671)
// The clause may run the extern, so the handler's clause row has `block` (R-NoAmbient clause 1), which `realtime` excludes (R-BoundSupply), as `foreign` in R-extern-foreign-handler.
//~ ERROR R-BoundSupply @14
//~ ERROR R-UnusedCap @13
extern "C" fn grab_c(a: Int) -> Int with { block } { a }
fn helper(x: Int) -> Int { grab_c(x) }
handler Noisy[p: Process] for Panic {
    terminal panic(m: Str) {
        helper(1);
        p.abort()
    }
}
fn render[q: Panic](x: Int) -> Int within realtime { x }
fn main[p: Process]() -> Int { with q = Noisy[p] { render[q](1) } }
//| extern "C" fn grab_c(a: Int) -> Int with { block } { a }
//| fn helper(x: Int) -> Int { grab_c(x) }
//| handler Noisy for Panic with p: Process {
//|     terminal fn panic(m: Str) { helper(1); p.abort() }
//| }
//| fn render(x: Int) -> Int within realtime with Panic { x }
//| fn main() -> Int with Process { with Noisy { render(1) } }
