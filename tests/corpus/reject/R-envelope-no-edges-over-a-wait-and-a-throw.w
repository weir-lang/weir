// corpus.md §5.K.208 R-envelope-no-edges-over-a-wait-and-a-throw ❌ R-Envelope: `app` runs `g` within no edges; the closure waits on `p` and throws to `t`, both outside it
// Found by breaking the self-hosted check: with a mutant of `taken` (envelope.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Envelope @8
//~ UNCHECKED violation effect-row
effect Park { linear op park() -> Unit; }
handler Wake for Park { linear park() cont k { resume k(()) } }
fn app(g: fn() -> Unit within edges {}) -> Unit { g() }
fn h[p: Park, t: Throw]() -> Unit { app(|| -> Unit { p.park(); t.throw("x") }) }
fn main[t: Throw]() -> Unit { with w = Wake { h[w, t]() } }
