// corpus.md §5.K.2 R-par-scalar-local-write-race ❌ R-Par: both branches of a `par` write a scalar local of the clause
// The local holds an `Int`, which the interpreter reads and writes without walking its place while the data-race monitor records nothing (decision 12274); once the `par` forks, the monitor records, and unchecked it reports the second branch's read racing with the first's write.
//~ ERROR R-Par @9
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = 1;
        par[th] i in 0..2 { x = x +% 1; () };
        x
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
