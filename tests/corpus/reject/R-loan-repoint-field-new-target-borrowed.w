// corpus.md §5.S.2 R-loan-repoint-field-new-target-borrowed ❌ R-Loan: a shared borrow of `k` taken before `h.r` is re-pointed to `k` is ended by the `&mut k` stored there, and the write through the field lands on `k` (decision 9390)
// The store's value is `&mut k`, which ends `t`'s loan of `k` (R-Loan clause 5); the re-point replaces what `h` holds with that loan, so `*h.r = 22` writes `k`. Unchecked, frozen-referent reports `*t`.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let n = 1;
    let k = 9;
    let h = S1 { r: &mut n };
    let t = &k;
    h.r = &mut k;
    *h.r = 22;
    *t
}
