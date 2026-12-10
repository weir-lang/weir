// corpus.md §5.V R-task-arena-alloc-beside-handle-read ❌ R-Spawn: a task reads a box in an arena while its parent task allocates through the arena (a precision loss of the `Spawn` stack's deletion)

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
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
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
// The task form of A-spawn-arena-alloc-beside-handle-read, retired with the `Spawn` stack (decision 13500): an allocation writes the arena's allocator state, one storage node of its own that no handle into the region reaches (R-Owner clause 12), and the task's `Ref` reads a value the bump never moves, so the program is safe and the monitor agrees on every path (115 paths, value 2). It is refused all the same: the task's record holds the owner `o` as a dependency (R-Held clause 5), which the allocation writes. A precision loss: a task holding an owner for its lifetime alone (the backlog item of decision 13232).
//~ ERROR R-Spawn @70
struct P: forget copy { x: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let o = arena[al]();
            let h = alloc_ref(o, P { x: 1 });
            with s = Scope[t](t.open()) {
                s.fork(|| -> Unit { let y = h.x; () });
                let h2 = alloc_ref(o, P { x: 2 });
                atomic_store(&out, h2.x, SeqCst)
            }
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
