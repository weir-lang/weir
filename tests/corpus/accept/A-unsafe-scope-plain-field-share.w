// corpus.md §5.W.2 A-unsafe-scope-plain-field-share ✅ R-UnsafeScope clause 6: outside `unsafe`, a shared borrow of a raw-holding struct's plain `Int` field lends no write, so it is safe (value 3)
// Decision 2360 (kills `Index::synchronised` and `synchronised_in` replaced by `true`, decision 2282): only a field holding an `Atomic` or `Mutex` in place, or a type parameter, is written through `&`; `&s.n` reads an `Int`, so clause 6 leaves it to safe code. R-unsafe-scope-nested-atomic-share is the neighbour whose field holds an `Atomic`.
//~ OUTCOME value 3
struct In: forget { a: Atomic[u8] }
struct S: forget { p: Ptr[heap] Int, n: Int, i: In }
fn main() -> Int {
    let s = unsafe { S { p: ptr_null<Int>(), n: 3, i: In { a: atomic(0u8) } } };
    let r = &s.n;
    *r
}
