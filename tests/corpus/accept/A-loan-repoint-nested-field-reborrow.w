// corpus.md §5.S.2 A-loan-repoint-nested-field-reborrow ✅ value 25: `s = &mut *h.s.r; h.s.r = &mut k; *h.s.r = 22; *s = 3`: an exclusive reborrow through a nested field's old `&mut` survives the field's re-point and the write through its new value (decision 9390)
// `S2`'s other field `a` holds no borrow and needs no destruction, so the path `s.r` covers every part of `h` able to hold one and the store replaces what `h` holds (R-Store clause 1). The write through `h.s.r` lands on `k`, never `n`, which `s` writes.
//~ OUTCOME value 25
struct S1: forget { r: &mut Int }
struct S2: forget { a: Int, s: S1 }
fn main() -> Int {
    let n = 1;
    let k = 9;
    let h = S2 { a: 0, s: S1 { r: &mut n } };
    let s = &mut *h.s.r;
    h.s.r = &mut k;
    *h.s.r = 22;
    *s = 3;
    *s +% *h.s.r
}
