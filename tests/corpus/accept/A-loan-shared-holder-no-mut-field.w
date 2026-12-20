// corpus.md §5.S.4 A-loan-shared-holder-no-mut-field ✅ R-Loan: `s.p = pick(&s.n, &k)` stores into `s` a result that holds the shared loan of `s.n`, a `Bool` field holding no `&mut`, then `s.n = true` ends that loan and `*s.p` reads `k`: only a shared loan of a place holding an `&mut` lends what it points to (R-Loan clauses 14, 21; decision 15420)
// Rust accepts its twin. The neighbour of R-loan-shared-holder-call-result-write: the loan of `s.n` lends no storage behind `s.w`, so `s`, whose type borrows no `Bool`, does not keep it, and the write of `s.n` ends nothing `s` holds.
struct S: forget { p: &Int, n: Bool, w: &mut Int }
fn pick(a: &Bool, b: &Int) -> &Int { b }
fn main() -> Int {
    let o = 1;
    let k = 2;
    let z = 0;
    let s = S { p: &z, n: false, w: &mut o };
    s.p = pick(&s.n, &k);
    s.n = true;
    *s.p
}
