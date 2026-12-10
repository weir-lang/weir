// corpus.md §5.X.1 R-framealloc-slots-backing-ends ❌ R-Escape
//
// The table outlives the `with` of its backing allocator: `t` depends on `b`'s instance (R-FrameAlloc clause 3), so it is R-Escape where it leaves `b`'s `with`. Unchecked, `spawn`'s `task(f)` allocates a frame through the inactive `Bump` (ambient monitor).
//~ ERROR R-Escape @21
//~ ERROR R-Escape @22
//~ UNCHECKED violation ambient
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
    let t: Slots[Unit, once] = with b = Bump[al] { slots[b]() };
    with ex = Pool[th](t) { ex.spawn(|| -> Unit { event("task") }) };
    0
}
