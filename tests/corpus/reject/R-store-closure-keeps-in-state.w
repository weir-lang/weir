// corpus.md §5.K.207 R-store-closure-keeps-in-state ❌ R-Store: a closure of a clause, which nothing calls, stores a borrow of the perform site's in the state
// A store into the state is judged where it is written. (decision 16726).
//~ ERROR R-Store @5
effect E { tail op a(x: &Int) -> Int; }
handler H(mut m: &Int) for E { tail a(x: &Int) { let f = || -> Unit { replace(&mut self.m, x); }; 1 } }
fn main() -> Int { let z = 1; with h = H(&z) { h.a(&z) } }
