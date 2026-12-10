// corpus.md §5.K.68 R-kernel-deref-store-self-state ❌ W-Type: a clause writes `&self.f` through `r = &self.g`, a shared borrow
// `*r = v` through a shared borrow is W-Type, and the store lands nowhere a write through `r` cannot (`store_reach`, R-Store clause 1): `r`'s referent is frozen (W-Type clause 15), so `self`, handler storage that outlives the clause, gains no borrow of its own state, and only W-Type is reported (decision 12625; before it, the store was a weak update of all `r` reaches, `self` among them, and also R-Store). `KW.check`'s store through a borrow had the gap decision 2381 closes since the model's first stores: `self`'s storage, typed by the place written, never gained the origins. Static only.
//~ ERROR W-Type @6
effect E { tail op o() -> Int; }
handler H(mut f: Int, mut g: &Int) for E {
    tail o() { let r = &self.g; *r = &self.f; 3 }
}
fn main() -> Int { let y = 1; with h = H(1, &y) { h.o() } }
