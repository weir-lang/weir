// corpus.md §5.K.18 A-par-closure-writes-index ✅ R-Par

// A closure in a branch writes the branch's own index `i`. Outcome value 0. (executor mutation pass; kills `check_expr_kind`'s closure-write `<` → `<=`)
//~ OUTCOME value 0
effect E { tail op get() -> Int; }
handler C[th: Threads] for E shared cross {
    tail get() { 0 }
    finally { par[th] i in 0..2 { let g = || -> Unit { i = 1 }; g() } }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
