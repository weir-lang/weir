// The §1.3 row's growth: a group takes a slot of the table's array, which grows by a chunk
// through the table's backing where a `slot_group` finds no freed slot, as a `slot_new` does
// (R-FrameAlloc clause 1).
// Replaces tests/native/groups.rs `group_fan_out_grows_the_slot_array_by_a_chunk`.
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;

}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }

    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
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

handler Log[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { event("a"); up.alloc(l) }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with b = Log[al] {
        with t = Exec(slots[b]()) {
            with s = Scope[t](t.open()) {
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                s.fork(|| -> Unit {
                    with s2 = Scope[t](t.open()) {
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        s2.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () });
                        ()
                    }
                });
                ()
            }
        }
    };
    atomic_load(&out, SeqCst)
}

//> outcome: value 16
//> trace: a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f, f
