// corpus.md §5.R.2 R-par-exclusive ❌ R-Par

// `par` in the `finally` of an exclusive handler whose branches write `self.n`: the handler is not `shared cross`, and the branches write shared state. Data-race monitor.
//~ ERROR R-Par @9
//~ UNCHECKED violation data-race
effect E { tail op get() -> Int; }
handler C[th: Threads](mut n: Int) for E {
    tail get() { self.n }
    finally { par[th] i in 0..2 { self.n = self.n +% 1 } }
}
fn main[th: Threads]() -> Int { with c = C[th](0) { c.get() } }
