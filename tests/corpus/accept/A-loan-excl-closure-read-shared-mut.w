// corpus.md §5.K.54 A-loan-excl-closure-read-shared-mut ✅ R-Loan: calling a closure that writes nothing ends no loan, though its argument holds an exclusive one
// (kills `src/check/loans.rs:206:33: replace || with && in Checker<'_>::run_ends_loans`) `c` writes nothing, so its call ends nothing; were the exclusive loan `&*m` reaches taken as one the call writes through, the shared loan `r = &m` would freeze (W-Type clause 15) and `**r` be R-Loan. Value 2.
//~ OUTCOME value 2
fn main() -> Int {
    let x = 1;
    let m = &mut x;
    let r = &m;
    let c = |p: &Int| -> Int { *p };
    let k = c(&*m);
    **r +% k
}
