// corpus.md §5.J R-alias-capture-below-bounded ❌ R-BoundSupply: a `realtime` function installs a handler whose `linear` clause writes to a `Stdout` it was given
// The body's suspension captures the frames above the `with`, which lies inside `f`, and the clause then runs on `f`'s frame: unchecked, `effect-row` fires at the write, so the monitor still sees `f` below a capture (decision 4959). `realtime` admits any names, so declaring `s: Stdout` is no R-Residual; the root row `{io, block}` is held at the supply.
//~ ERROR R-BoundSupply @8
//~ UNCHECKED violation effect-row
effect Y { linear op y() -> Unit; }
handler H[s: Stdout] for Y { linear y() cont k { s.write("x\n"); resume k(()) } }
fn f[s: Stdout]() -> Unit within realtime { with h = H[s] { h.y() } }
fn main[s: Stdout]() -> Unit { f[s]() }
