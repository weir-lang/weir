// corpus.md §5.X.1 A-framealloc-slots-backing ✅ R-FrameAlloc
//
// A `Slots` table backed by a `shared` user `Alloc` handler with no state, a portable token: each of two tasks spawns another, so tasks are made on either worker and allocate their frames through it (R-FrameAlloc clauses 1 and 4). Every path ends `value 0`.
//~ OUTCOME value 0
//~ EVERY value 0
//~ TRACE outer, outer, inner, inner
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
handler Bump[up: Alloc] for Alloc shared region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    with b = Bump[al] {
        with ex = Pool[th](slots[b]()) {
            ex.spawn(|| -> Unit { ex.spawn(|| -> Unit { event("inner") }); event("outer") });
            ex.spawn(|| -> Unit { ex.spawn(|| -> Unit { event("inner") }); event("outer") })
        }
    };
    0
}
