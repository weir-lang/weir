// corpus.md §5.O.1 R-terminal-callback-param-passed-on ❌ R-Conform (a callback parameter passed on to a `terminal` op: its divergence is the caller's)

// `h` passes its callback parameter `g` to `d.die`; what `g` does is known only at `h`'s callers, and envelopes carry edges, not divergence, so the perform in `h` is rejected (R-Perform). `main` supplies a looping closure. Unchecked, the run exhausts its fuel.
//~ ERROR R-Conform @8
//~ UNCHECKED inconclusive fuel
effect Die { terminal op die(f: fn() -> Unit) -> !; }
handler D[f: Fatal] for Die { terminal die(cb: fn() -> Unit) { cb(); f.fatal("x") } }
fn h[d: Die](g: fn() -> Unit) -> Unit { d.die(g) }
fn main[f: Fatal]() -> Unit { with d = D[f] { h[d](|| -> Unit { loop {} }) } }
