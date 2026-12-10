// corpus.md §5.K.33 R-onabort-raise-clause-bound ❌ R-Bound: a `raise` clause aborting through `t` and a `finally` throwing on `t` require `t.throw: terminal` (R-OnAbort)
// (kills `src/check/handlers.rs:1362:34: replace < with > in Checker<'p>::check_handler_body`) The clause's abort through `t` crosses the `with`, so the handler's own check finds `finally`'s throw an R-OnAbort and infers `t.throw: terminal` into its bound; the `raise` `Catch` does not satisfy it (R-Bound at the `with`). A `raise` clause adds no R-Conform requirement, so the R-OnAbort one is the only one. Unchecked, the cleanup-escape monitor.
//~ ERROR R-Bound @11
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect E { raise op x() -> Unit; }
handler H[t: Throw] for E {
    raise x() { t.throw("clause") }
    finally { t.throw("fin") }
}
fn main() -> Unit { with t = Catch { with h = H[t] { h.x() } } }
