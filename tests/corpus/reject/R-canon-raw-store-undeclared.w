// corpus.md §5.W.17 R-canon-raw-store-undeclared ❌ R-DropRow: a canonical clause's raw store of its undeclared `T` counts as a destroy
// `KeepAny`'s clause writes `x: T` into raw storage, which hands it to whatever reclaims that storage, so R-Canon clause 3 checks `T`'s argument against the trait row `{ Alloc }` as for a destroy (R-TypeBound clause 10): `Box[heap] P` needs `Free`. Since decision 637 the trait row's `Alloc` frees `heap`, but the raw slot is reclaimed by the arena's region alone, so the check reads the store's region, not the row; the arena draws from a local bump allocator, its backing `alloc` being `tail` (R-Owner). Unchecked, the arena is released with the box still in its raw slot: the `raw` monitor, which here also flags the `unsafe` block's own leak (decision 618).
//~ ERROR R-DropRow @26
//~ UNCHECKED violation raw
use std::alloc::{bump_alloc};
effect Keep<Self_> { fallible op keep(x: Self_) -> Int row { Alloc }; }
handler KeepAny<T>[al: Alloc] for Keep<T> {
    fallible keep(x: T) {
        let buf = array_repeat(0u8, 8192);
        with b = Bump(array_view_mut(&mut buf), 0usize) {
            let a = arena[b]();
            with a {
                let p = alloc_raw<T>[a.alloc](1usize);
                unsafe { ptr_write(p, x) };
            };
            destroy a
        };
        1
    }
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc {
    tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } }
    tail free(p: Mem[_]) { discard p }
    tail resize(p: &mut Mem[_], l: Layout) { () }
}
canon Keep<Box[heap] P> = KeepAny<Box[heap] P>;
struct P: forget { n: Int }
fn main[al: Alloc]() -> Int {
    with h = canon Keep<Box[heap] P>[al] { h.keep(new[al] P { n: 7 }) }
}
