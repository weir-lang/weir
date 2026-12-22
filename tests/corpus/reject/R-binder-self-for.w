// corpus.md §5.V R-binder-self-for ❌ W-Name As R-binder-self-let with a counted `for`'s binder: the check reads `self.n` as the handler's field, the run finds the counter (decision 15984; ill-formed run)
//~ ERROR W-Name @5
//~ UNCHECKED ill-formed
effect G { tail op g() -> Int; }
handler H(n: Int) for G { tail g() { let t = 0; for self in 0..4 { t = t +% self.n }; t } }
fn main() -> Int { with h = H(3) { h.g() } }
