// corpus.md §5.K.18 R-par-shared-not-cross ❌ R-Par

// `par` in a `shared` handler that is not `cross`. Static only. (executor mutation pass; kills `par_denied` → `vec![]` and its `||` → `&&`)
//~ ERROR R-Par @8
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared {
    tail get() { 0 }
    finally { par[th] i in 0..2 { () } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
