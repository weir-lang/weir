// corpus.md §5.K.18 R-par-in-clause-closure ❌ R-Par

// `par` inside a closure in a clause: threads start only directly in a clause or `finally`. Static only. (executor mutation pass; kills `check_par`'s `ctx.resume_site` guard → `true`)
//~ ERROR R-Par @7
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { let g = || -> Unit { par[th] i in 0..2 { () } }; g(); 0 }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
