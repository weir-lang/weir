// corpus.md §5.S.4 R-loan-shared-ends-mut-mutex-local ❌ R-Loan: `l.with_lock(&h.m, …)` then `*h.a`: a `Mutex` payload's `&mut` beside a shared loan in one local: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H6, decision 7196; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p69-mutex-and-shared-local. A-loan-shared-field-mutex-local is the neighbour: the shared borrow of a distinct field.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct H: destruct { m: Mutex[S2], a: &Int }
fn main[l: Lock]() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    let h = H { m: mutex(S2 { r: m }), a: w };
    l.with_lock(&h.m, |p: &mut S2| -> Unit { *p.r = 5 });
    let x = *h.a;
    destroy h;
    x
}
