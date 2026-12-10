// corpus.md §5.S.4 R-loan-use-ends-reborrow-holder-mut-borrow ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `S { a: w, m: m }` moves `m` into the holder, then written through `p = &mut s`, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H2's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p62-mutmut-beside-shared (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-holder-mut-borrow is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @12
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let s = S { a: w, m: m };
    let p = &mut s;
    *(*p).m = 5;
    *s.a
}
