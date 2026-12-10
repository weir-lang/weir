// corpus.md §5.K.19 R-exec-wake-orders-plain-write ❌ R-Spawn, R-Migrate

// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)






    }
}
// --- case ---
// As R-exec-shared-plain-write, but the second `tick` runs only after the first task wakes the second: the wake's release into the slot and `slot_next`'s acquire order the writes. Unchecked, the run ends in an outcome. (executor mutation pass; kills `slot_release` → `Default::default()`) As R-exec-shared-plain-write, but the second `tick` runs only after the first task wakes the second: the slot's release and `slot_next`'s acquire order the writes, so the unchecked run ends in an outcome. R-Spawn and R-Migrate are conservative here. The inner task's capture of `c`, whose `with` encloses `ex`'s, is no R-Escape since decision 1848.
//~ ERROR R-Spawn @60
//~ ERROR R-Spawn @62
//~ ERROR R-Migrate @63
//~ UNCHECKED outcome
effect Tick { tail op tick() -> Unit; }
handler Counter(mut n: Int) for Tick shared { tail tick() { self.n = self.n +% 1 } }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with c = Counter(0) {
        with ex = Pool[rx, th](slots[al]()) {
            ex.spawn(|| -> Unit {
                let w = ex.waker();
                ex.spawn(|| -> Unit { c.tick(); ex.wake(w) });
                ex.park(w);
                c.tick()
            });
            ()
        }
    };
    0
}
