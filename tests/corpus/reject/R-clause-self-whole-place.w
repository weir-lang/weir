// corpus.md §5.K.1 R-clause-self-whole-place ❌ W-Type A clause matches on `&self` or pops from `self`: handler state used whole as a place is reported as such, not as a value of a type named `self`
//~ ERROR W-Type @6
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
effect E { tail op ping() -> Int; }
handler H(n: Int) for E { tail ping() { match &self { } } }
handler Q(n: Int) for E { tail ping() { let k = pop(self); 1 } }
fn main() -> Int { with h = H(0) { h.ping() } }
