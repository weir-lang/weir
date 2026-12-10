// corpus.md §5.K.20 R-envelope-blame-cap ❌ R-Bound

// A callback's A edge outside the callee's envelope is blamed on the capability that causes it, even beside an S edge the envelope admits, so inference narrows `h`'s `t.throw` to `terminal` and the root's `Throw` fails `h`'s bound at the call. (kills `src/check/calls.rs:1084:39: delete ! in Checker<'p>::check_call`, which blamed the admitted S edge, a fixed cause, too)
// Unchecked, `effect-row` fires where the closure's `t.throw` takes an A edge out of its `edges {S}` envelope (decision 7110).
//~ ERROR R-Bound @11
//~ UNCHECKED violation effect-row
effect Park { linear op park() -> Unit; }
handler Wake for Park { linear park() cont k { resume k(()) } }
fn app(g: fn() -> Unit within edges {S}) -> Unit { g() }
fn h[p: Park, t: Throw]() -> Unit { app(|| -> Unit { p.park(); t.throw("x") }) }
fn main[t: Throw]() -> Unit { with w = Wake { h[w, t]() } }
//| fn app(g: fn() -> Unit within edges {S}) -> Unit { g() }
//| fn h[p: Park, t: Throw]() -> Unit { app(|| -> Unit { p.park(); t.throw("x") }) }
//| fn main[t: Throw]() -> Unit { with w = Wake { h[w, t]() } }
