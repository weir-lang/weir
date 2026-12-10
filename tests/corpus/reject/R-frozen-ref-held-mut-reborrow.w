// corpus.md §5.S.2 R-frozen-ref-held-mut-reborrow ❌ W-Type: R-frozen-rc-held-mut-reborrow through an `alloc_ref` cell's `&mut n`
// The cell is handle storage, as an `Rc`'s payload is; `s = &*q.r` leaves it through the `&mut n` made outside a handle and takes the run's stamp (decision 7105). W-Type rejects `*q.r = 5` (W-Type clause 15), the one report (R-Loan's at `*s` went with decision 7770); unchecked, `*s` after it is a frozen-referent hit.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let s = &*q.r;
    *q.r = 5;
    *s
}
