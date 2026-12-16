// corpus.md §5.W.17 A-canon-raw-store-forget ✅ R-Canon: a canonical clause's raw store of a `T` whose argument needs no destruction
// R-canon-raw-store-undeclared at `P: forget`: the raw store counts as a destroy of `T` (R-TypeBound clause 10), and destroying `P` needs nothing outside the trait row, so the declaration checks; the slot left in the released arena holds nothing to destroy (decision 618). The arena draws from a local bump allocator, since an owner's backing `alloc` is `tail` and the trait row's `Alloc` is `fallible` (R-canon-raw-store-arena-backing, decision 637).
//~ OUTCOME value 1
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
canon Keep<P> = KeepAny<P>;
struct P: forget { n: Int }
fn main[al: Alloc]() -> Int {
    with h = canon Keep<P>[al] { h.keep(P { n: 7 }) }
}
