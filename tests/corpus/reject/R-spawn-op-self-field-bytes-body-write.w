// corpus.md §5.L.11 R-spawn-op-self-field-bytes-body-write ❌ R-Loan, R-Spawn
// R-spawn-op-self-field-finally-body-write with a `&Array[1] u8` field: the task reads byte 0 through `q = self.b` while the resumed body writes it with `byte_put` (decision 617). The write ends `e`'s loan (R-Loan) and is R-Spawn beside the task, a live cross-thread child (R-Spawn clause 21, decision 13231). Data-race monitor (bytes).
//~ ERROR R-Loan @82
//~ ERROR R-Spawn @84
//~ UNCHECKED violation data-race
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
effect E { once op wait() -> Unit; }
handler H[t: Tasks portable migrates cross, p: Panic](s: Slots[Unit, once], b: &Slice u8) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        let q = self.b;
        with g = Scope[t](t.open()) {
            g.fork(|| -> Unit { let x = byte_at[p](q, 0); if x == 9u8 { event("saw9") } else { event("saw0") } });
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc, p: Panic]() -> Int {
    let buf: Array[1] u8 = array_repeat(0u8, 1);
    with t = Exec[th](slots[al]()) {
        t.yield_now();
        with e = H[t, p](slots[al](), array_view(&buf)) {
            e.wait();
            let ok = byte_put(array_view_mut(&mut buf), 0, 9u8);
            ()
        }
    };
    from<u8, Int>(byte_at[p](array_view(&buf), 0))
}
