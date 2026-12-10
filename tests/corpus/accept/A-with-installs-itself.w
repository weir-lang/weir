// corpus.md §5.A A-with-installs-itself ✅ a clause installs its own handler (R-With: recursion through the handler's published summary)

// `R`'s `tail` clause installs `R` again, directly. A `with` learns its handler's clauses from the summary its body instance published (R-With clause 4), so a cycle of installations is recursion through summaries, checked in rounds like recursive functions (decision 334; before it, the per-`with` recheck of the clauses would not end, and the cycle was R-With). `R(3)` recurses three times. Unbounded (`handler R for Rd { tail read() { with h = R { h.read() } } }`) it is accepted too, and its run ends inconclusive at the depth limit.
//~ OUTCOME value 3
effect Rd { tail op read() -> Int; }
handler R(n: Int) for Rd { tail read() { if self.n == 0 { 0 } else { with h = R(self.n -% 1) { h.read() +% 1 } } } }
fn main() -> Int { with r = R(3) { r.read() } }
