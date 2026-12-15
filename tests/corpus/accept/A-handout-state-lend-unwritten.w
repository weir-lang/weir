// corpus.md §5.K A-handout-state-lend-unwritten ✅ a field declared without `mut` and plain through shared borrows leaves its clause: no clause or `finally` writes `self.k` while the `with` body runs, so `p` outlives `bump`'s write of `self.n` (R-HandOut clause 8, R-SharedState clause 8)
//~ OUTCOME value 2
// --- shared setup ---
effect Rd { tail op peek() -> &Bool; tail op bump() -> Unit; }
handler S(k: Bool, mut n: Int) for Rd shared {
    tail peek() { &self.k }
    tail bump() { self.n = self.n +% 1 }
}
fn main() -> Int { with h = S(true, 1) { let p = h.peek(); h.bump(); if *p { 2 } else { 0 } } }
