// corpus.md §5.V R-callback-writes-generic-handle-task ❌ R-Spawn: a generic `apply<X>` calling `f: fn(&X)`, instantiated with `X = Ref[q] Node`, writes `q` beside a forked task reading through its copy of `y`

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
// R-callback-writes-generic-handle-spawn with a task (decision 13230): `apply` publishes "writes the storage behind `X`", which is what the handles in its instantiation reach, here `q`, which the task's copy of `y` reaches. Unchecked: `data-race`.
//~ ERROR R-Spawn @73
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn apply<X>(x: &X, f: fn(&X) -> Unit portable) -> Unit {
    f(x)
}
fn top<q: region>[t: Tasks portable migrates cross](y: Ref[q] Node) -> Unit {
    go[t](y, |p: &Ref[q] Node| -> Unit { (*p).v = 2 })
}
fn go<q: region>[t: Tasks portable migrates cross](y: Ref[q] Node, f: fn(&Ref[q] Node) -> Unit portable) -> Unit {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { let k = y.v; });
        t.yield_now();
        apply<Ref[q] Node>(&y, f)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with t = Exec[th](slots[al]()) { top[t](r) };
    r.v
}
