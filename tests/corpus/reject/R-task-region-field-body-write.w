// corpus.md §5.V R-task-region-field-body-write ❌ R-Spawn: `finally` forks into a scope a task reading the node its field's handle borrow reaches, resumes the body inside the scope, and the body writes the node through a copy of the handle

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
// R-spawn-region-field-child-body-write with a task (found by stream PortRejC, round r13000): a task held by the scope is a cross-thread child that captures what the fields borrow and has not ended where `finally` resumes the body, so the instance reads beside the body (R-Spawn clause 21; decision 13231), which may not write what its node reaches, region storage included. At the base only a pending `Spawn` child marked it. Unchecked: `data-race`.
//~ ERROR R-Spawn @87
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
effect E { once op wait() -> Unit; }
handler H<q: region>[t: Tasks portable migrates cross](s: Slots[Unit, once], r: &Ref[q] Node) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        let p = self.r;
        with g = Scope[t](t.open()) {
            g.fork(|| -> Unit { let x = (*p).v; if x == 5 { event("saw5") } else { event("saw1") } });
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let r2 = r;
    with t = Exec[th](slots[al]()) {
        t.yield_now();
        with e = H[t](slots[al](), &r) {
            e.wait();
            r2.v = 5
        }
    };
    r.v
}
