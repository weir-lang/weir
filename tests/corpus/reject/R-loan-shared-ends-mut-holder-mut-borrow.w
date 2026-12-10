// corpus.md §5.S.4 R-loan-shared-ends-mut-holder-mut-borrow ❌ R-Loan: `p = &mut s; *(*p).m = 5; *s.a`: the holder of both written through an `&mut` of it: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H2, decision 7194; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p62-mutmut-beside-shared. A-loan-shared-other-local-holder-mut-borrow is the neighbour: the shared borrow of another local `k`.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
struct S: forget { a: &Int, m: &mut Int }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    let s = S { a: w, m: m };
    let p = &mut s;
    *(*p).m = 5;
    *s.a
}
