// corpus.md §5.S.2 R-frozen-box-whole-written-field-borrow ❌ R-Loan: R-frozen-box-field-written's neighbour, a box's contents replaced whole through `&mut *b` while a shared borrow of one of its fields is live
// `&mut *b` ends `w`'s loan of `b.a` (R-Loan). Unchecked, `*m = P { … }` writes the box's `P` whole, which stamps each of its fields (`stamp_write`), so the read through `w` meets `a` written after `w` was taken: frozen-referent. Were only the `P` whole stamped, `w`'s walk, which checks the field, would read `value 6`.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct P: forget { a: Int, b: Int }
fn main[al: Alloc]() -> Int {
    let b = new[al] P { a: 1, b: 2 };
    let w = &b.a;
    let m = &mut *b;
    *m = P { a: 6, b: 7 };
    let x = *w;
    destroy b;
    x
}
