// corpus.md §5.J R-bound-edge-suspend ❌ R-Residual: a function within `edges {A}` performs a suspending op on a handler made outside it
// The body's edges are held to the limit's `edges` (R-Residual). The suspension captures the frames above the outer `with`, the limited call's among them: `effect-row` observes edge `S` at the capture (`M::suspend`, `row_edge`) and fires, as the limit lacks it (core.md §8.22).
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
effect Y { linear op y() -> Unit; }
handler H for Y { linear y() cont k { resume k(()) } }
fn f[h: Y]() -> Unit within edges {A} { h.y() }
fn main() -> Unit { with h = H { f[h]() } }
