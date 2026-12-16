// corpus.md §5.X.1 R-framealloc-slots-excl-one-thread ❌ R-FrameAlloc, R-Linear
//
// As R-framealloc-slots-excl-backing with `Pool` running its tasks on the `with`'s thread: R-FrameAlloc clause 4 is static and rejects the exclusive `Bump` though every task frame is allocated on the thread that made it. Unchecked, those allocations trip nothing, and the run reaches the linear `l` it drops (linear monitor), which pins the migration monitor at `task(f)` to a thread other than the allocator's.
//~ ERROR R-FrameAlloc @22
//~ ERROR R-Linear @24
//~ UNCHECKED violation linear
use std::alloc::{bump_alloc};
struct L: linear {}
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
handler Bump(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
fn main() -> Int {
    let b_buf = array_repeat(0u8, 16384); with b = Bump(array_view_mut(&mut b_buf), 0usize) {
        with ex = Pool(slots[b]()) { ex.spawn(|| -> Unit { event("task") }) }
    };
    let l = L {};
    0
}
