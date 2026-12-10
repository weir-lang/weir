// corpus.md §5.W.2 R-unsafe-scope-nested-atomic-share ❌ R-UnsafeScope: outside `unsafe`, `&s.i` lends a raw-holding struct's field whose struct holds an `Atomic` in place, a cell written through `&`
// Decision 2360 (kills `synchronised_in`'s `Ty::Named` arm deleted, decision 2282): `Index::synchronised` follows fields held in place, so `In`'s `a` makes `&s.i` lend a write into `S`'s fields, which clause 6 keeps inside `unsafe`; the `atomic_store` through it is that write. Static only: nothing reads `s.i.a` after it, so no monitor fires (unchecked, value 3).
//~ ERROR R-UnsafeScope @8
struct In: forget { a: Atomic[u8] }
struct S: forget { p: Ptr[heap] Int, n: Int, i: In }
fn main() -> Int {
    let s = unsafe { S { p: ptr_null<Int>(), n: 3, i: In { a: atomic(0u8) } } };
    let r = &s.i;
    atomic_store(&(*r).a, 1u8, Relaxed);
    s.n
}
