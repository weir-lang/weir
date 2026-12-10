// corpus.md §5.K.1 R-clause-borrow-self-whole ❌ W-Type A clause borrows `self` whole: the handler's state has no type and is reached only field by field (decision 274; ill-formed run)
//~ ERROR W-Type @5
//~ UNCHECKED ill-formed
effect E { tail op ping() -> Int; }
handler H(n: Int) for E { tail ping() { let r = &self; 1 } }
fn main() -> Int { with h = H(0) { h.ping() } }
