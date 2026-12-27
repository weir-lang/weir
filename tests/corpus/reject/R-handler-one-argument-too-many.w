// corpus.md §5.W.25 R-handler-one-argument-too-many ❌ W-Arity: a `with` that gives a handler more than its fields is refused for that, whatever its clauses would do with the rest (decision 16793)
//~ ERROR W-Arity @5
effect E { tail op m() -> Int; }
handler H(mut n: Int) for E { tail m() { self.n } }
fn main() -> Int { with h = H(1, 2) { h.m() } }
