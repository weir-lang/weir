// corpus.md §5.S.4 R-loan-use-ends-reborrow-holder-call-field ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `S { a: w, m: m }` moves `m` into the holder, then `set(s.m)`, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H2's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p63-call-on-field (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-holder-call-field is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn set(x: &mut Int) -> Unit { *x = 5 }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let s = S { a: w, m: m };
    set(s.m);
    *s.a
}
