// corpus.md §5.V R-binder-local-like-cap ❌ W-Name, R-Par A `finally` local spelled like the handler's `Threads` capability: `par[w]` resolved to the capability in the checker and to the closure at run time (decision 271; ill-formed run)
//~ ERROR W-Name @11
//~ ERROR R-Par @12
//~ UNCHECKED ill-formed
effect E {
    tail op ping() -> Unit;
}
handler P[w: Threads] for E shared cross {
    tail ping() { () }
    finally {
        let w = || -> Unit { () };
        par[w] i in 0..2 { w() }
    }
}
fn main[th: Threads]() -> Unit { with h = P[th] { h.ping() } }
