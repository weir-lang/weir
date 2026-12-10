// corpus.md §5.A A-with-installs-through-fn ✅ a clause installs its own handler through a function (R-With: recursion through summaries)

// The neighbour of A-with-installs-itself: `R`'s clause calls `mk`, which installs `R` again; the `with` in `mk` instantiates `R`'s published facts, whose call of `mk` used `mk`'s summary. `mk(3)` recurses three times.
//~ OUTCOME value 3
effect Rd { tail op read() -> Int; }
fn mk(n: Int) -> Int { with h = R(n) { h.read() } }
handler R(n: Int) for Rd { tail read() { if self.n == 0 { 0 } else { mk(self.n -% 1) +% 1 } } }
fn main() -> Int { mk(3) }
