// corpus.md §5.K.104 A-spawn-with-body-closure-literal-reads ✅ R-spawn-with-body-closure-literal-beside's neighbour: the literal only reads the node beside a task, and the write waits for the scope to end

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
// Value 5: the task, joined before the scope's `with` ends, saw 1. The task reads the node through a copy of the handle (a `Ref` is `copy`, captured by value, R-Held clause 4) while the scope body's closure reads it too. Was a user `Spawn` handler's `elsewhere` child, then a clause forking into the scope it was given: a clause may not hand over a task holding a handle into its handler's region parameter (R-Held clause 10, decision 13230), with no written form in a clause (decision 13232), so the task is forked by the code binding the region.
//~ OUTCOME value 5
//~ TRACE saw0
//~ EVERY value 5
struct Node: forget copy { v: Int }
fn call(f: fn() -> Unit) -> Unit {
    f()
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let r2 = r;
    with t = Exec[th](slots[al]()) {
        with sc = Scope[t](t.open()) {
            sc.fork(|| -> Unit {
                let x = r.v;
                if x == 5 { event("saw5") } else { event("saw0") }
            });
            call(|| -> Unit {
                let y = r2.v;
                ()
            })
        }
    };
    r2.v = 5;
    r.v
}
