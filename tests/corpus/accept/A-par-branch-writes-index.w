// corpus.md §5.K.18 A-par-branch-writes-index ✅ R-Par

// A branch assigns its own index `i`, which no other branch shares. Outcome value 0. (executor mutation pass; kills `write_access`'s `<` → `<=`)
//~ OUTCOME value 0
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..2 { i = 1 } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
