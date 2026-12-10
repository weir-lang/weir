// corpus.md §5.S.2 A-loan-repoint-field-write-new ✅ value 1: `s = &*h.r; h.r = &mut k; *h.r = 22; *s`: re-pointing a struct field's `&mut` ends the holder's hold on the old loan, so the write through the field lands on `k` and `s`, taken through the old value, still reads `n` (decision 9390)
// `h.r` is every part of `S1` able to hold a borrow, so the store leaves `h` holding what `&mut k` holds and nothing of `&mut n`, as `h = S1 { r: &mut k }` would (R-Store clause 1); `s`'s loan of `n` is no place the write meets (R-Loan clause 15). Rust accepts it (an assignment kills the loans of `*h.r`). Base joined the stored loan into what `h` held, so `*h.r` pointed at `n` and `k` and the write ended `s`; a local cursor (`t = &mut k`) was accepted already.
//~ OUTCOME value 1
struct S1: forget { r: &mut Int }
fn main() -> Int {
    let n = 1;
    let k = 9;
    let h = S1 { r: &mut n };
    let s = &*h.r;
    h.r = &mut k;
    *h.r = 22;
    *s
}
