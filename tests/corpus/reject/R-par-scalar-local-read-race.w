// corpus.md §5.K.2 R-par-scalar-local-read-race ❌ R-Par: one branch of a `par` writes a scalar local of the clause while the other reads it
// As `R-par-scalar-local-write-race`, with the racing access a read by name into another local: the interpreter's copy of a scalar local stands aside while the data-race monitor records (decision 12274), and unchecked the monitor reports the read.
//~ ERROR R-Par @10
//~ UNCHECKED violation data-race
effect E { tail op run() -> Int; }
handler C[th: Threads] for E shared cross {
    tail run() {
        let x = 1;
        let y = 0;
        par[th] i in 0..2 { if i == 0 { x = 5; () } else { y = x; () } };
        y
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.run() } }
