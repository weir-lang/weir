// corpus.md §5.P A-bound-on-handler ✅ A bound written on a handler's capability parameter is where inference starts

// `handler H[t: Throw { throw: terminal }] for E { tail x() { event("x"); let u = U { x: 1 }; destroy[t] u } }` declares `throw: terminal` though no clause throws (it supplies `t` to a `destroy[t]` of a struct with no glue, a use, decision 648), and a `terminal` `Quiet` satisfies it. Value `()`, trace `x`. Before decision 125 a handler's bound was W-Type (R-bound-on-handler). A bound declared on a handler's capability parameter is where inference starts: `H` declares `throw: terminal` although its clauses never throw, and a terminal `Throw` satisfies it.
//~ OUTCOME value ()
//~ TRACE x
effect E { tail op x() -> Unit; }
struct U: destruct { x: Int }
handler Quiet[f: Fatal] for Throw { terminal throw(m: Str) { f.fatal(m) } }
handler H[t: Throw { throw: terminal }] for E { tail x() { event("x"); let u = U { x: 1 }; destroy[t] u } }
fn main[f: Fatal]() -> Unit { with t = Quiet[f] { with h = H[t] { h.x() } } }
