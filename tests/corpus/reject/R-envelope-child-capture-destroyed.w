// corpus.md §5.K.59 R-envelope-child-capture-destroyed ❌ R-Escape, R-Envelope: a forked task whose capture is destroyed is in scope at a callback call: an abort would leave while it may still run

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
// A task an abort from `g` unwinds runs until its scope's `with` ends there, so what it depends on must be owned at the call (the abort at `g()` checked as a trial, `callback_edges`; `admitted_edges` before decision 721): the task reads `b`, destroyed before `g()`, so `helper`'s envelope for `g` excludes A and passing an aborting closure is R-Envelope; the scope's end, joining a task that depends on the destroyed `b`, is R-Escape. Unchecked, the task reads `b` after the destroy (`object-liveness`).
//~ ERROR R-Escape @71
//~ ERROR R-Envelope @73
//~ UNCHECKED violation object-liveness
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
struct P: forget { x: Int }
fn helper[a: Alloc, f: Free, t: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    let b = new[a] P { x: 0 };
    with n = Scope[t](t.open()) {
        n.fork(|| -> Unit { let y = b.x; () });
        destroy b;
        g()
    }
}
fn main[th: Threads, a: Alloc, f: Free]() -> Unit { with t = Exec[th](slots[a]()) { with c = Catch { helper[a, f, t](|| -> Unit { c.throw("x") }) } } }
