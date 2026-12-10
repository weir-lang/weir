// corpus.md §5.K.59 R-envelope-guard-callback-aborts ❌ R-Envelope: a guard block calls a callback parameter, so the callback's envelope admits no A edge
// `h`'s guard calls `f`, so `f`'s envelope loses A (decision 33); `main` passes a closure that throws (R-Envelope). Unchecked, the throw escapes the `on_abort` block. (kills `delete restrict_callbacks(ctx, &be.calls, NO_ABORT); [stmt.delete_call]`)
//~ ERROR R-Envelope @7
//~ UNCHECKED violation cleanup-escape
fn g[t: Throw](n: Int) -> Int { if n < 0 { t.throw("neg") } else { n } }
fn h[t: Throw](f: fn() -> Unit, n: Int) -> Int { g[t](n) on_abort { f() } }
fn main[t: Throw]() -> Int { h[t](|| -> Unit { t.throw("again") }, 0 -% 1) }
