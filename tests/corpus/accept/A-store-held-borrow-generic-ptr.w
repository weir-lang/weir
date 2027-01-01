// corpus.md §5.K.198 A-store-held-borrow-generic-ptr ✅ R-Store clause 13: a call handed `&mut **r`, `r` an element of an `&mut Buf<&mut Int>` parameter, and a borrow of a block local stores nothing the local outlives: `Buf` holds its borrow type only as its type argument (its storage is a `Ptr<T>`), so the storage behind the element is typed by that argument, an `&mut Int`, whose pointee holds no borrow (decision 5080)
// The R-Store simplification attempt's prototype P2 typed that storage by the borrow-typed fields and payloads alone, as for a type with no type arguments; `Buf` has none (it holds its elements through a `Ptr<T>` field), so the storage was the whole `Buf<&mut Int>` and the call R-Store @9, where the program ends with value 5. Value 5.
//~ OUTCOME value 5
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut};
fn put(p: &mut Int, q: &Int) -> Unit { *p = *q }
fn f[pa: Panic](v: &mut Buf<&mut Int>) -> Int {
    let r = buf_mut<&mut Int>[pa](v, 0usize);
    let y = 5;
    put(&mut **r, &y);
    0
}
fn main[a: Alloc, fr: Free, pa: Panic]() -> Int {
    let x = 1;
    let v = buf_with_capacity<&mut Int>[a](1usize);
    buf_push<&mut Int>[a](&mut v, &mut x);
    f[pa](&mut v);
    destroy[fr] v;
    x
}
