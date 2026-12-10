// corpus.md §5.K.18 R-par-closure-writes-shared ❌ R-Par

// A closure in a branch writes `c`, a `finally` local the branches share (data-race monitor). (executor mutation pass.) The write is judged in the closure's body, where it runs, and at the call, which runs code that writes `c`; the literal's own check of the closure's summary is gone (decision 779).
//~ ERROR R-Par @14
//~ ERROR R-Par @16
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally {
        let c = 0;
        par[th] i in 0..2 {
            let g = || -> Unit {
                c = 1
            };
            g()
        }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
