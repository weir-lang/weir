// corpus.md §5.S.1 A-par-closure-reads ✅ R-par-closure-written-before's neighbour

// `w` only reads `c`. Value (). R-par-closure-written-before's neighbour: `w` only reads `c`, which the branches may share.
//~ OUTCOME value ()
effect E { tail op ping() -> Unit; }
handler P[th: Threads] for E shared cross {
    tail ping() { () }
    finally {
        let c = 0;
        let w = || -> Unit { let y = c; () };
        par[th] i in 0..2 { w() }
    }
}
fn main[th: Threads]() -> Unit { with h = P[th] { h.ping() } }
