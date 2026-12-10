// corpus.md §5.S.4 R-loan-use-ends-reborrow-mutex-local ❌ R-Loan: `w = &*m`, a reborrow through `m`, is held across a use of `m` itself: `H { m: mutex(S2 { r: m }), a: w }` moves `m` into a `Mutex` payload beside `w`, written under `with_lock`, which ends `w` (clause 14, a use of an `&mut` ends the reborrows taken through it), and `w` is read after (hole H6's reborrow form, decision 7181; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the ExclusiveProbe reborrow variant of the round's LoanAudit p69-mutex-and-shared-local (spikes/r7100-loan/audit/reborrow/). A-loan-reborrow-read-before-mutex-local is the neighbour: the reborrow read before `m` is used.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct H: destruct { m: Mutex[S2], a: &Int }
fn main[l: Lock]() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let h = H { m: mutex(S2 { r: m }), a: w };
    l.with_lock(&h.m, |p: &mut S2| -> Unit { *p.r = 5 });
    let x = *h.a;
    destroy h;
    x
}
