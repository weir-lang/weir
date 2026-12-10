// corpus.md §5.S.2 A-frozen-rc-held-mut-reborrow-handle-written ✅ value 8: R-frozen-rc-held-mut-reborrow's neighbour, another field of the `Rc`'s payload written under the reborrow
// `s` reaches `n` through the payload's `&mut`; `(*q).a = 5` writes the payload itself, handle storage every copy of `q` may write (R-Loan clause 17), which no borrow freezes and `s` does not reach: `*s` reads 3 (decision 7105).
//~ OUTCOME value 8
struct S2: forget { a: Int, r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 3;
    let q = rc[al](S2 { a: 0, r: &mut n });
    let s = &*(*q).r;
    (*q).a = 5;
    let x = *s +% (*q).a;
    destroy q;
    x
}
