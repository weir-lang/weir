// corpus.md §5.W.17 A-effect-generic-is-sorted ✅ R-Loan: a generic loop over a buffer compares element borrows through a `shared` effect capability (Expressiveness probe i15_effect_ord_shared)
// `is_sorted<T>[lt: Lt<T> shared]` performs `lt.lt(&v[i], &v[i - 1])` each iteration. `lt` declares no `keep` parameter and returns `Bool`, so the element borrows are not handed to `lt`'s state and the next iteration's borrows meet no loan (R-HandOut clause 4; formerly R-Loan, decision 647). Value 1.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
effect Lt<T> { tail op lt(a: &T, b: &T) -> Bool; }
handler IntLt for Lt<Int> shared { tail lt(a: &Int, b: &Int) { *a < *b } }
fn is_sorted<T>[lt: Lt<T> shared, p: Panic](v: &Buf<T>[_]) -> Bool {
    let ok = true;
    let i = 1usize;
    loop {
        if if ok { i < v.len } else { false } {
            ok = if lt.lt(buf_ref_checked<T>[p](v, i), buf_ref_checked<T>[p](v, sub[p](i, 1usize))) { false } else { true };
            i = add[p](i, 1usize);
        } else { break }
    };
    ok
}
fn main[al: Alloc, fr: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[al](0usize);
    buf_push<Int>[al](&mut v, 1);
    buf_push<Int>[al](&mut v, 2);
    buf_push<Int>[al](&mut v, 3);
    let t = with h = IntLt { if is_sorted<Int>[h, p](&v) { 1 } else { 0 } };
    destroy v;
    t
}
//| effect Lt<T> { fn lt(a: &T, b: &T) -> Bool; }
//| handler IntLt: shared for Lt<Int> { fn lt(a: &Int, b: &Int) { *a < *b } }
//| fn is_sorted<T>(v: &Buf<T>) -> Bool with Lt<T> shared, Panic {
//|     let ok = true;
//|     let i = 1usize;
//|     while ok && i < v.len { ok = !lt(&v[i], &v[i - 1usize]); i = i + 1usize; }
//|     ok
//| }
