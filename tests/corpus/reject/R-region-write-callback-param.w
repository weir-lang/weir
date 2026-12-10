// corpus.md §5.D.1 R-region-write-callback-param ❌ R-Spawn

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
// A call of a callback parameter may write the region storage its arguments reach: `apply` shares `x` with a task forked into its scope and, after a suspension, hands `x` to `f`. `apply` holds `f` across a migrating suspension, so `f` is `portable`, and a closure handed for a `portable` callback runs as a cross-thread child: its write through its parameter is R-Spawn where it is handed (R-Spawn clauses 7 and 13, decision 309). The task's copy of `x` is a local reaching `q` in the scope (R-Held clause 5, decision 13230), so `apply`'s call of `f`, which may write `q`, is R-Spawn too.
//~ ERROR R-Spawn @65
//~ ERROR R-Spawn @71
//~ UNCHECKED violation data-race
struct Node: forget copy { v: Int }
fn apply<q: region>[t: Tasks portable migrates cross](x: Ref[q] Node, f: fn(Ref[q] Node) -> Int portable) -> Int {
    with s = Scope[t](t.open()) { s.fork(|| -> Unit { let k = x.v; () }); t.yield_now(); f(x) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let k = 0;
    with t = Exec[th](slots[al]()) { let j = apply[t](r, |p: Ref[a] Node| -> Int { p.v = 5; 0 }); () };
    r.v +% k
}
