// corpus.md §5.L.17 A-clause-held-route-group-forwarder ✅ R-clause-param-portable-from-op-task's written form: the op declares its callback `held`, the clause's own parameter type omits it, and the handler forwards the perform site's literal, which calls a captured closure, to a task of its Δ_inst `Tasks` through a `Group` field
// Decision 239's property in R-Held clause 1's form: the clause binds what the perform site passed, a task literal checked where it is written (R-Held clauses 4 and 8), so the clause may hand it on although its parameter type says only `fn() -> Unit`. The route is applied to its argument inside the perform site's literal; what this form cannot write is the reject case's clause, which passes the callback a value of its own and joins the task before its `resume` (decision 13560). Value `()` (the merge read's w8, spikes/r13000-mergeread-a/progs/).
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
//~ OUTCOME value ()
//~ EVERY value ()
effect Route { tail op call_route(r: held fn() -> Unit) -> Unit; }
handler HRoute[t: Tasks portable migrates cross](g: Group) for Route shared cross {
    tail call_route(r: fn() -> Unit) { t.spawn_in(&self.g, r) }
    finally { t.join(&self.g); t.close(self.g) }
}
fn main[th: Threads, al: Alloc]() -> Unit {
    with t = Exec[th](slots[al]()) {
        with rt = HRoute[t](t.open()) {
            let f = |x: Int| -> Int { x +% 1 };
            rt.call_route(|| -> Unit { let v = f(1); () })
        }
    }
}
