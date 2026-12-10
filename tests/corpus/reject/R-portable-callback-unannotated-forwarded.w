// corpus.md §5.V R-portable-callback-unannotated-forwarded ❌ R-Bound, R-Spawn, R-Migrate, R-Escape, R-Envelope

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
// Passing an unannotated callback `g: fn(Int) -> Int` for a `portable` callback parameter (in a function call or an op perform) is rejected by R-Spawn because `g`'s captures are unknown; unchecked, `main` supplies a closure capturing `c: Rc[heap] Int` (`violation migration`). The clause's `portable` parameter has a referent in the perform site's frame, which its task holds, so `forward`'s inferred bound may ask `rt: any` for the non-portable `g` it hands over (R-Migrate clause 6, decision 3668), which `main`'s `HRoute` does not meet (R-Bound). A task may not capture a clause's parameter, which ends when the clause returns: `HRoute`'s clause is R-Escape (a loss of the `Spawn` stack, whose `cross` child could). A clause's callback parameter called in a task takes no edge there, which the op's envelope does not promise (R-Envelope, decision 13071), and `spawn_route`'s inferred bound asks `t: inside(route)`, which `forward`'s `t` does not meet for `g` (R-Bound at 82, decision 13070).
//~ ERROR R-Envelope @69
//~ ERROR R-Escape @70
//~ ERROR R-Spawn @80
//~ ERROR R-Bound @81
//~ ERROR R-Spawn @81
//~ ERROR R-Migrate @87
//~ UNCHECKED violation migration
effect Route { tail op call_route(r: fn(Int) -> Int portable) -> Unit; }
handler HRoute[t: Tasks portable migrates cross] for Route {
    tail call_route(r: fn(Int) -> Int portable) {
        t.spawn(|| -> Unit { let v = r(1); () })
    }
}
fn spawn_route[t: Tasks portable migrates cross](route: fn(Int) -> Int portable) -> Unit {
    t.spawn(|| -> Unit {
        let r = route(1);
        ()
    })
}
fn forward[t: Tasks portable migrates cross, rt: Route](g: fn(Int) -> Int) -> Unit {
    rt.call_route(g);
    spawn_route[t](g)
}
fn main[th: Threads, alloc: Alloc, fr: Free]() -> Unit {
    let c = rc[alloc](5);
    with t = Exec[th](slots[alloc]()) {
        with rt = HRoute[t] {
            forward[t, rt](|x: Int| -> Int { x +% *c })
        }
    };
    destroy c;
}
