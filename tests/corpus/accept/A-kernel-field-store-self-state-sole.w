// corpus.md §5.K.68 A-kernel-field-store-self-state-sole ✅ value 3: a clause stores `&self.f` into the only borrow field of a local that already borrows `self`, then resumes: the store lands in the local alone (decision 9390)
// The path `x.p` covers every part of `R` able to hold a borrow, so the store replaces what `x` holds and lands nowhere `x` reaches (R-Store clause 1): no borrow of `self` reaches handler storage, and `x` is dead at `resume`. Before decision 9390 a store into a field was a weak update of its root and all the root reaches, so this was R-Store and R-Loan (R-kernel-field-store-self-state keeps that program with a second borrow field).
//~ OUTCOME value 3
effect E { once op o() -> Int; }
struct R: forget copy { p: &Int, n: Int }
handler H(mut f: Int) for E {
    once o() cont k {
        let x = R { p: &self.f, n: 0 };
        x.p = &self.f;
        resume k(3)
    }
}
fn main() -> Int { with h = H(1) { h.o() } }
