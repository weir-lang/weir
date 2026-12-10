// corpus.md §5.S.4 R-loan-shared-ends-mut-mutex-one-arg ❌ R-Loan: `g[l](&h)` with `h = H { m: mutex(S2 { r: m }), a: w }`: a `Mutex` payload's `&mut` beside a shared loan in one argument, written under `with_lock`: `w = &n`, taken while `m` holds `&mut n`, ends that `&mut` (clause 14), so every later use of `m` uses an ended loan (hole H6, decision 7196; decisions 7180, 7200)
// Accepted at `bd8dc47bf`, where the run reads `w` after the write (frozen-referent): the round's LoanAudit p68-mutex-and-shared-in-one-arg. A-loan-shared-field-mutex-one-arg is the neighbour: the shared borrow of a distinct field.
//~ ERROR R-Loan @15
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct H: destruct { m: Mutex[S2], a: &Int }
fn g[l: Lock](h: &H) -> Int {
    l.with_lock(&(*h).m, |p: &mut S2| -> Unit { *p.r = 5 });
    *(*h).a
}
fn main[l: Lock]() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &n;
    let h = H { m: mutex(S2 { r: m }), a: w };
    let x = g[l](&h);
    destroy h;
    x
}
