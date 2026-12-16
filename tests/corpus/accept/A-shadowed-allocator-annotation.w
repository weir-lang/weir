// corpus.md §5.K.14 A-shadowed-allocator-annotation ✅ A user allocator's name in a type denotes its own region identity, so a shadowing allocator's `Box[p]` is the inner region
// `Pool`'s receiver is exclusive: a `shared` one reaches `*self.buf` through its state, where `&mut *self.buf` writes through an `&mut` that is a shared borrow there (W-Type, decision 7711).
// (kills `src/check/places.rs:297:42: replace match guard c.owns_region with false in Checker<'p>::resolve_regions`)
//~ OUTCOME value 1
//~ TRACE free
use std::alloc::{bump_alloc};
struct N: forget { x: Int }
handler Pool(mut buf: &mut Slice u8, mut used: usize) for Alloc { fallible alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
handler PoolFree[a: Alloc] for Free shared region a { tail free(p: Mem[_]) { discard p; event("free") } }
fn main() -> Int {
    let p_buf = array_repeat(0u8, 4096); with p = Pool(array_view_mut(&mut p_buf), 0usize) {
        let p_buf = array_repeat(0u8, 4096); with p = Pool(array_view_mut(&mut p_buf), 0usize) {
            with pf = PoolFree[p] {
                let b: Box[p] N = new[p] N { x: 1 };
                let n = b.x;
                destroy b;
                n
            }
        }
    }
}
//| struct N: forget { x: Int }
//| handler Pool: shared for Alloc { fallible alloc(l: Layout) { () } }
//| handler PoolFree[a: Alloc]: shared for Free in a { tail free(p: Mem) { event("free") } }
//| fn main() -> Int {
//|     with p = Pool {
//|         with p = Pool {
//|             with pf = PoolFree[p] {
//|                 let b: Box[p] N = new[p] N { x: 1 };
//|                 let n = b.x;
//|                 destroy b;
//|                 n
//|             }
//|         }
//|     }
//| }
