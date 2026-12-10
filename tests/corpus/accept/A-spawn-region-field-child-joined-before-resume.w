// corpus.md §5.L.11 A-spawn-region-field-child-joined-before-resume ✅ R-spawn-region-field-child-body-write with the task joined before the body runs: `finally` forks it from a closure it calls, whose scope joins it when it returns, and only then resumes the body that writes the node (decision 2640)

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
// A region write ends no loan (R-Loan), and R-Spawn clause 21 puts `H`'s instance beside its body only while a task that reads what the fields borrow has not ended where `finally` resumes it: here none is. Before decision 2640 the data-race monitor ran the resumed body, a task of `H`, on a strand that acquired only the body's own clock, not the code of the worker that resumed it, so the child's read raced with the body's write although the closure's block had joined the child (mutation fuzzer, seed 20261101, mutant 740034). Every path: value 5. Ported from a `NurseryOn` child (the `Spawn` stack is gone).
//~ OUTCOME value 5
//~ EVERY value 5
//~ TRACE saw1
struct Node: forget copy { v: Int }
effect E { once op wait() -> Unit; }
handler H<q: region>[t: Tasks portable migrates cross](s: Slots[Unit, once], r: &Ref[q] Node) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        let p = self.r;
        let go = || -> Unit {
            with ns = Scope[t](t.open()) {
                ns.fork(|| -> Unit { let x = (*p).v; if x == 5 { event("saw5") } else { event("saw1") } });
            }
        };
        go();
        if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { () };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let r2 = r;
    with t = Exec[th](slots[al]()) {
        with e = H[t](slots[al](), &r) {
            e.wait();
            r2.v = 5
        }
    };
    r.v
}
