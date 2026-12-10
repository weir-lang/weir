// corpus.md §5.S.2 A-loan-handle-field-borrow-own-storage ✅ value 6: R-loan-handle-field-borrow-rc's neighbour: under `y = &(*q).r`, the write is of the handle's own storage, `(*q).k = 5`
// Storage past a handle lends no loan (R-Loan clause 17): `y` reborrows only what the payload's `&mut n` points to (decision 7210), which a write of another field of the payload does not reach. Value 1 + 5.
//~ OUTCOME value 6
struct S2: forget { r: &mut Int, k: Int }
fn main[al: Alloc]() -> Int {
    let n = 1;
    let q = rc[al](S2 { r: &mut n, k: 0 });
    let y = &(*q).r;
    (*q).k = 5;
    let x = **y +% (*q).k;
    destroy q;
    x
}
