// corpus.md §5.A A-with-finally-installs-itself ✅ `finally` installs its own handler (R-With: recursion through the handler's published summary)

// A-with-installs-itself with the installation in `finally`: a `with` instantiates its handler's published `finally` effect (R-With clause 4), so the cycle is recursion through summaries (decision 334; before it, `finally` was rechecked at each `with` like the clauses, and both `with`s of `R` were R-With). Unbounded it is accepted too, and its run ends inconclusive at the depth limit.
//~ OUTCOME value 2
//~ TRACE again, again
effect Rd { tail op read() -> Int; }
handler R(n: Int) for Rd { tail read() { self.n } finally { if self.n == 0 { () } else { with h = R(self.n -% 1) { event("again"); h.read(); () } } } }
fn main() -> Int { with r = R(2) { r.read() } }
