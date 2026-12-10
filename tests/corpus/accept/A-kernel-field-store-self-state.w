// corpus.md §5.K.68 A-kernel-field-store-self-state ✅ value 3: a clause stores `&self.f` into a field of a local beside a second borrow field, both borrowing `self`, then resumes: the store lands in the local alone (decision 12625)
// A store into part of a place is a weak update of its root (`store_origins`, `add_origins`) where the path leaves a borrow field beside it (`q`; decision 9390, A-kernel-field-store-self-state-sole for the one-field form), and past the root it lands only where a write through the root would (`store_reach`, R-Store clause 1): `x`'s fields are shared borrows, whose referent `self` is frozen (W-Type clause 15), so no borrow of `self`'s own state reaches handler storage and `x` is dead at `resume`. Before decision 12625 the store went on to all `x` reaches, `self` among them, and this was R-Store and R-Loan.
//~ OUTCOME value 3
effect E { once op o() -> Int; }
struct R: forget copy { p: &Int, q: &Int, n: Int }
handler H(mut f: Int) for E {
    once o() cont k {
        let x = R { p: &self.f, q: &self.f, n: 0 };
        x.p = &self.f;
        resume k(3)
    }
}
fn main() -> Int { with h = H(1) { h.o() } }
