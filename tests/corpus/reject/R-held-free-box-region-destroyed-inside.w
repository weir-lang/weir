// corpus.md §5.V R-held-free-box-region-destroyed-inside ❌ R-Escape: R-held-box-region-free-outlives with the arena bound outside the executor's `with` and destroyed inside it: the task destroying the box through `a.free` still holds the arena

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
// Decision 13242 (ReviewRegion2's f5; decision 13241's `r5` with the arena bound outside the `with`): `hand`'s `inside(f)` is met, and the call's record holds `a`, so `destroy[fr] a` inside the `with` is R-Escape. Unchecked: `region-liveness`.
//~ ERROR R-Escape @72
//~ UNCHECKED violation region-liveness
struct Node: forget copy { v: Int }
struct C: forget { n: Int }
fn hand[t: Tasks portable migrates cross, f: Free](b: Box[_] C) -> Unit {
    t.spawn(move(b on_abort { destroy[f] b }) || -> Unit { let k = b.n; destroy[f] b })
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with t = Exec[th](slots[al]()) {
        with a { let b = new[a.alloc] C { n: 1 }; hand[t, a.free](b) };
        destroy[fr] a
    };
    0
}
