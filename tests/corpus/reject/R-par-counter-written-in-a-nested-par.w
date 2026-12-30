// corpus.md §5.K.17 R-par-counter-written-in-a-nested-par ❌ R-Par: a closure writes the counter of a `par` around the one whose branches call it (decision 16992)
//~ ERROR R-Par @10
//~ ERROR R-Par @11
//~ UNCHECKED violation data-race
effect E {
    tail op get() -> Int;
}
handler C[th: Threads migrates] for E shared cross {
    tail get() { 0 } finally { par[th] i in 0..2 {
        let g = || -> Unit { i = 1 };
        par[th] i in 0..2 { g() };
        g()
    }
    }
}
fn main[th: Threads]() -> Int { with c = C[th] { c.get() } }
