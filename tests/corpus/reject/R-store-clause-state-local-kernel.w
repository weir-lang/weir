// corpus.md §5.L.4 R-store-clause-state-local-kernel ❌ R-Store: a `tail` clause stores a borrow of its own local into a handler field, inside Kernel W
// Handler state outlives the clause, and a place rooted at `self` is storage outside locals, so a borrow stored there is rejected at the store (R-Store clause 2; `KW.check`'s handler-state store, decision 752). Pins the fragment's R-Store name. Unchecked, `get` reads `x` after the clause's scope ended (borrow-liveness monitor).
//~ ERROR R-Store @7
//~ UNCHECKED violation borrow-liveness
effect E { tail op set() -> Unit; tail op get() -> Int; }
handler H(mut f: &Int) for E {
    tail set() { let x = 7; self.f = &x }
    tail get() { *self.f }
}
fn main() -> Int { let y = 1; with h = H(&y) { h.set(); h.get() } }
