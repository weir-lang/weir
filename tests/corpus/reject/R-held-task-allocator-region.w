// corpus.md §5.K.21 R-held-task-allocator-region ❌ R-Escape
// A task handed to `ex` captures `q: &Box[p] V`, whose type names the region of the user allocator `p`; `region_binder` finds that region's binder, `p`'s instance, while its `with` is in scope (decision 257), so the task depends on `p`, which ends before `ex`'s `finally` runs it (decision 258). R-Escape where the `with` body's block ends with the task holding `b`, and where the `with` ends with it holding `p`: both reported at the spawn, the store that made the task depend on them (decision 2240). Cont-capture monitor.
//~ ERROR R-Escape @23
//~ UNCHECKED violation cont-capture
use std::alloc::{bump_alloc};
struct V: forget { id: Int }
handler Fixed(mut buf: &mut Slice u8, mut used: usize) for Alloc { tail alloc(l: Layout) { unsafe { mem_from_ptr(bump_alloc(bytes_storage(&mut *self.buf), &mut self.used, &l), l.size) } } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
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
fn main[al: Alloc]() -> Int {
    with ex = Pool(slots[al]()) {
        let p_buf = array_repeat(0u8, 4096); with p = Fixed(array_view_mut(&mut p_buf), 0usize) {
            let b = new[p] V { id: 1 };
            let q = &b;
            ex.spawn(|| -> Unit { let w = q.id; event("task") });
            forget b;
            ()
        };
        ()
    };
    0
}
