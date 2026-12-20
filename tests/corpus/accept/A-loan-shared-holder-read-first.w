// corpus.md §5.S.4 A-loan-shared-holder-read-first ✅ R-Loan: `r = get(&w0)` borrows what the `&mut` in `w0` points to through a shared borrow of `w0`, read before `*w0 = 5` writes it: a loan ended after its last use ends nothing anyone sees (R-Loan clauses 14, 15; decision 15420)
// Rust accepts its twin. The neighbour of R-loan-shared-holder-call-result-write: the result is held by a local, not by the holder of the `&mut`, so the write is no use of what holds the ended loan.
fn get(x: &&mut Int) -> &Int { &**x }
fn main() -> Int {
    let o = 41;
    let w0 = &mut o;
    let r = get(&w0);
    let v = *r;
    *w0 = 5;
    v +% o
}
