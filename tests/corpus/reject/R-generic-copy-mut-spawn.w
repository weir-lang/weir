// corpus.md §5.V R-generic-copy-mut-spawn ❌ R-TypeBound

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
// `par1` treats `x: T` as inert because `T: copy` (`has_mut_borrow` is false for it), so the task it forks may capture `x` while it also calls `f(x)`. Before decision 254 R-TypeBound admitted `&mut Int` for `T: copy` (an `&mut` is copied), and the task and its forker both wrote `v`. `par1` yields after forking, so its call runs beside the task on the other worker. Unchecked: `data-race`.
//~ ERROR R-TypeBound @74
//~ UNCHECKED violation data-race
fn par1<T: copy portable>[t: Tasks portable migrates cross](x: T, f: fn(T) -> Unit portable) -> Unit {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { f(x) });
        t.yield_now();
        f(x)
    }
}
struct C: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let c = C { v: 0 };
    let rv = &mut c.v;
    with t = Exec[th](slots[al]()) {
        par1<&mut Int>[t](rv, |p: &mut Int| -> Unit { *p = *p +% 1 })
    };
    c.v
}
