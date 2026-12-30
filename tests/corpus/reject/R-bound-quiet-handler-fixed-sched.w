// corpus.md §5.K.17 R-bound-quiet-handler-fixed-sched ❌ R-Bound, R-UnusedCap

// `Wrap`'s clause calls `g[p, m]`, which suspends on `p` (a `Fixed` scheduling point) and is given `m`: the fact keeps both, so R-Bound stays at `h[s]`. (decision 126 mutation pass; kills `Eff::schedule`'s `delete !`)
//~ ERROR R-Bound @14
//~ ERROR R-UnusedCap @11
effect P { linear op p() -> Unit; }
effect Q { tail op go() -> Unit; }
effect R { linear op r() -> Unit; }
handler HP for P { linear p() cont k { resume k(()) } }
handler Sleeper for Q { tail go() { with io = LocalExecutor { io.readable() } } }
fn g[a: P, x: Q]() -> Unit { a.p() }
handler Wrap[p: P, m: Q] for R shared { linear r() cont k { g[p, m](); resume k(()) } }
pub fn h[c: R quiet]() -> Unit { c.r() }
fn f[p: P, m: Q]() -> Unit { with s = Wrap[p, m] { h[s]() } }
fn main() -> Unit { with p = HP { with m = Sleeper { f[p, m]() } } }
