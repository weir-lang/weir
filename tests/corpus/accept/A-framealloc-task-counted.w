// corpus.md §5.X.1 A-framealloc-task-counted ✅ R-FrameAlloc: a task's frame is a chunk taken by its table's backing `alloc` at `task(f)` and given back by its `free` when the task ends
//
// `slots[b]()` backs the table with `Log`, a `shared` stateless handler over the root (a portable token, R-FrameAlloc clause 4). Each `task(f)` takes its frame chunk by `Log`'s `alloc` and the task gives it back by `Log`'s `free` once it returns (clause 1), so each task's event sits between an `a` and an `f`; the body's own continuation, parked by `wait()`, is a `with` body's and takes none. Natively the same clauses run (`tests/native.rs`).
//~ OUTCOME value 0
//~ TRACE a, a, t1, f, a, t2, f, f
effect Exec {
    once op wait() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Solo(s: Slots[Unit, once]) for Exec shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
handler Log[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { event("a"); up.alloc(l) }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc]() -> Int {
    with b = Log[al] {
        with ex = Solo(slots[b]()) {
            ex.spawn(|| -> Unit { event("t1") });
            ex.wait();
            ex.spawn(|| -> Unit { event("t2") })
        }
    };
    0
}
