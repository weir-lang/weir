// corpus.md §5.K.14 A-clause-local-arg-not-callback ✅ A clause-local `Int` named like an enclosing callback parameter is not that callback

// the clause hands it to `lg` without making `g` re-enter `lg`. (kills `src/check/flow.rs:403:33: replace match guard ctx.callbacks.contains_key(x.as_str()) with true in callback_args`)
//~ OUTCOME value ()
//~ TRACE log, log
effect Log { tail op log(n: Int) -> Unit; }
handler L for Log { tail log(n: Int) { event("log") } }
effect Ping { tail op ping() -> Unit; }
handler P[lg: Log] for Ping { tail ping() { let g = 1; lg.log(g) } }
fn run[lg: Log](g: fn() -> Unit) -> Unit {
    with p = P[lg] { p.ping() };
    g()
}
fn main() -> Unit {
    with lg = L {
        run[lg](|| -> Unit { lg.log(2) })
    }
}
//| effect Log { tail op log(n: Int) -> Unit; }
//| handler L for Log { tail log(n: Int) { event("log") } }
//| effect Ping { tail op ping() -> Unit; }
//| handler P[lg: Log] for Ping { tail ping() { let g = 1; lg.log(g) } }
//| fn run[lg: Log](g: fn() -> Unit) -> Unit {
//|     with p = P[lg] { p.ping() };
//|     g()
//| }
//| fn main() -> Unit {
//|     with lg = L {
//|         run[lg](|| -> Unit { lg.log(2) })
//|     }
//| }
