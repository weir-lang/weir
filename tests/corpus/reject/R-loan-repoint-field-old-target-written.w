// corpus.md §5.S.2 R-loan-repoint-field-old-target-written ❌ R-Loan: after `h.r` is re-pointed to `k`, a write of `n` itself still ends `s`, the borrow taken through the field's old value (decision 9390)
// The re-point ends `h`'s hold on `&mut n` and nothing else: `s` holds a loan of `n`, which the write `n = 5` ends (R-Loan clause 15). Unchecked, frozen-referent reports `*s`.
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let n = 1;
    let k = 9;
    let h = S1 { r: &mut n };
    let s = &*h.r;
    h.r = &mut k;
    n = 5;
    *s
}
