// corpus.md §5.Q A-call-edge-supplied-kind ✅ `fn f[q: Panic](n: Int) -> Int { if n > 0 { q.panic("x") } else { () }; n }`, `fn main[q: Panic]() -> Int { f[q](1) }`

// `f` is checked under `panic: raise`, its declared kind, but the root serves `panic` at `terminal`, so in weir the call is no A edge (edges come from the kind in scope, Principle 5). `check₂` took a call's A edge from the
// callee's bounds, so `main`, whose root capabilities cannot abort, could abort and was rejected; since decision 130 it takes the edge from the supplied signature, as weir does. Halt "x". `f` is checked under `panic: raise`,
// the declared kind; the root serves `panic` at `terminal`, so in weir the call is no A edge. The proved W₂ checker (§9) takes the call's A edge from `f`'s bound and rejects `main`, whose root capabilities cannot abort.
//~ OUTCOME halt "x"
//~ TRACE fatal:x
fn f[q: Panic](n: Int) -> Int { if n > 0 { q.panic("x") } else { () }; n }
fn main[q: Panic]() -> Int { f[q](1) }
