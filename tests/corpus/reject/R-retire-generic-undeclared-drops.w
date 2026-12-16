// corpus.md §5.V R-retire-generic-undeclared-drops ❌ R-TypeBound
// `ret_t` pushes its `x: T`, with no written `drops` bound, into a `Buf<T>` it destroys, so a caller's `T` must be destroyable with no capability: `Box[p] N` frees through `pf`, which the undeclared bound does not supply (decision 643).
//~ ERROR R-TypeBound @19
use std::alloc::{bump_alloc};
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
struct N: forget { x: Int }
handler Pool(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
handler PoolFree[a: Alloc] for Free region a { tail free(p: Mem[_]) { discard p } }
fn ret_t<T: portable>[al: Alloc](x: T) -> Unit {
    let v = buf_with_capacity<T>[al](1usize);
    buf_push<T>[al](&mut v, x);
    destroy v
}
fn main[al: Alloc]() -> Unit {
    let p_buf = array_repeat(0u8, 4096);
    with p = Pool(array_view_mut(&mut p_buf), 0usize) {
        with pf = PoolFree[p] {
            let bx = new[p] N { x: 1 };
            ret_t<Box[p] N>[al](bx)
        }
    }
}
