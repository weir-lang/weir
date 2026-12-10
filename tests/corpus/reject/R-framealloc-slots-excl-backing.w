// corpus.md §5.X.1 R-framealloc-slots-excl-backing ❌ R-FrameAlloc, R-Spawn
//
// As A-framealloc-slots-backing with `Bump` an exclusive receiver: an outer task runs on either worker and its `spawn` clause allocates the inner task's frame through `Bump`, a thread-affine token (R-FrameAlloc clause 4). Each child captures `ex`, whose `Slots` field depends on `Bump`'s instance, which entering `ex` enters on the child's thread (R-Spawn clause 17, decision 660). Unchecked, migration monitor on a path where a worker other than `main`'s thread runs the outer task.
//~ ERROR R-FrameAlloc @23
//~ ERROR R-Spawn @24
//~ ERROR R-Spawn @25
//~ UNCHECKED violation migration
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
handler Bump[up: Alloc](tag: Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    with b = Bump[al](0) {
        with ex = Pool[th](slots[b]()) {
            ex.spawn(|| -> Unit { ex.spawn(|| -> Unit { event("inner") }); event("outer") });
            ex.spawn(|| -> Unit { ex.spawn(|| -> Unit { event("inner") }); event("outer") })
        }
    };
    0
}
