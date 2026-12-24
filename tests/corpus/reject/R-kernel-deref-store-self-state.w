// corpus.md §5.K.68 R-kernel-deref-store-self-state ❌ W-Type, R-Store: a clause writes `&self.f` through `r = &self.g`, a shared borrow
// `*r = v` through a shared borrow is W-Type. The store lands where `r` points (R-Store clause 9), in `self`, handler storage that outlives the clause, so the borrow of its own state is refused too (decision 16260; before it, decision 12625 had the store land nowhere). Static only.
//~ ERROR R-Store @7
//~ ERROR W-Type @7
effect E { tail op o() -> Int; }
handler H(mut f: Int, mut g: &Int) for E {
    tail o() { let r = &self.g; *r = &self.f; 3 }
}
fn main() -> Int { let y = 1; with h = H(1, &y) { h.o() } }
