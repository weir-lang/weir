// corpus.md §5.F R-spawn-owner-shared-backing ❌ R-Spawn: as R-spawn-owner-excl-backing with `Trace` a `shared` portable handler: the owner may go to the task's thread, but the task's allocation through it writes its allocator state, a capture
// Decision 660: an owner is as portable as the backing instance it enters, so no R-Bound. Before decision 774 this was accepted because `alloc_raw[s.alloc]` wrote nothing, while `alloc_ref(s, …)` in the task was already R-Spawn (R-Spawn clause 14: a task only reads what it captures). Nothing else allocates through `s`, so no monitor fires: a precision loss shared with `alloc_ref`.
//~ ERROR R-Spawn @33
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
handler Trace[up: Alloc] for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al] {
        let s = arena[t]();
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { with s { let f = alloc_raw<Int>[s.alloc](140000usize); () }; });
            ()
        };
        1
    }
}
