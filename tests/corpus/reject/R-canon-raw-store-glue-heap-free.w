// corpus.md §5.K.54 R-canon-raw-store-glue-heap-free ❌ R-DropRow: a canonical clause's raw store of a `T` whose argument's glue frees a region the raw storage is not in
// (kills `src/check/reflect.rs:869:33: replace match guard rs.contains(&gr) with true in Checker<'p>::canon_raw_store`) `G`'s glue takes `f: Free[heap]`, but `KeepAny` writes its `T` into an arena's raw storage, which reclaims the slot with the arena's `free` alone (decision 618).
//~ ERROR R-DropRow @25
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
canon Keep<G> = KeepAny<G>;
struct G: destruct {} drop[f: Free[heap]] { event("g") }
fn main() -> Int { 0 }
