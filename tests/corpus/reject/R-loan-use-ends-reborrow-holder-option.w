// corpus.md §5.S.4 R-loan-use-ends-reborrow-holder-option ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `Some<S>(S { a: w, m: m })` moves `m` into an enum payload beside `w`, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H2's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p67-option-pair (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-holder-option is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let o = Some<S>(S { a: w, m: m });
    match o { Some(s) => { *s.m = 5; *s.a }, None => 0 }
}
