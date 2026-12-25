// corpus.md §5.K.207 R-store-clause-keeps-its-parameter ❌ R-Store: a clause stores its `&` parameter in its handler's state: the caller's borrow ends before the state does, and no word of the op says so
// The caller's `x` outlives the `with` here, which the clause is not judged by.
//~ ERROR R-Store @6
//~ UNCHECKED outcome
effect E { tail op o(p: &Int) -> Int; }
handler H(mut f: &Int) for E { tail o(p: &Int) { self.f = p; *p } }
fn main() -> Int { let x = 1; with e = H(&x) { e.o(&x) } }
