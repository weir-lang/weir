// corpus.md §5.K.207 R-store-finally-borrow-of-own-field ❌ R-Store: `finally` stores a borrow of one field of its handler's state in another
// The state is no local storage, though it ends right after.
//~ ERROR R-Store @6
//~ UNCHECKED outcome
effect E { tail op o() -> Int; }
handler H(mut a: &Int, n: Int) for E { tail o() { *self.a } finally { self.a = &self.n; event("fin") } }
fn main() -> Int { let x = 1; with e = H(&x, 2) { e.o() } }
