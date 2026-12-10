// corpus.md §5.S.4 R-loan-use-ends-reborrow-one-arg ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `f(S { a: w, m: m })` moves `m` into the argument beside `w`, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H3's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p58-one-value-aliasing-mut-shared (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-one-arg is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn f(s: S) -> Int { *s.m = 5; *s.a }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    f(S { a: w, m: m })
}
