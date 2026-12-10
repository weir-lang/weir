// corpus.md §5.F A-spawn-child-reads-op-result-of-excl ✅ R-Spawn: a task reads through an op result that borrows the state of an exclusive handler `H`, obtained through `G`, whose Δ_inst is `H`: the task enters no instance, so its identity set is empty (value 3)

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
// --- case ---
// Decision 7990 (verdict change, rejected before): a task's tokens are its code's identity set (R-Spawn clause 6), and what its captures reach is judged as storage only; the `handout` matrix's `hsb-*-spn` rows. `xs` is the parent's own array, only read. Ported from a `NurseryOn` child (the `Spawn` stack is gone).
//~ OUTCOME value 3
//~ EVERY value 3
effect Src { tail op get(i: usize) -> &Int; }
handler H(b: &Array[4] Int) for Src { tail get(i: usize) { array_ref(self.b, 0usize) } }
effect Next { tail op next() -> Option<&Int>; }
handler G[s: Src] for Next { tail next() { Some<&Int>(s.get(0usize)) } }
fn main[th: Threads, al: Alloc]() -> Int {
    let xs: Array[4] Int = [3, 4, 5, 6];
    with h = H(&xs) {
        let x = with g = G[h] { g.next() };
        let out = atomic<Int>(0);
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { atomic_store(&out, match x { Some(r) => *r, None => 0 }, (SeqCst)) })
        };
        atomic_load(&out, (SeqCst))
    }
}
