// corpus.md §5.J R-alias-supply-clause-runs ❌ R-BoundSupply: a `realtime` function panics through a supplied handler whose clause calls an undeclared extern
// As R-extern-foreign-handler, but `render` panics, so the supplied clause runs inside it and its `foreign` is done there (R-BoundSupply clause 2). Unchecked, `effect-row` fires at the extern call.
//~ ERROR R-BoundSupply @10
//~ UNCHECKED violation effect-row
extern "C" fn log_it(x: Int) -> Int { x }
handler Noisy[p: Process] for Panic {
    terminal panic(m: Str) { log_it(1); p.abort() }
}
fn render[q: Panic](x: Int) -> Int within realtime { if x > 0 { q.panic("hot") } else { x } }
fn main[p: Process]() -> Int { with q = Noisy[p] { render[q](1) } }
