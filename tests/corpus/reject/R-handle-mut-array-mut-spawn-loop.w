// corpus.md §5.S.2 R-handle-mut-array-mut-spawn-loop ❌ W-Type: R-handle-mut-array-mut-spawn inside a `loop`: each iteration makes `m = array_mut(&mut d.a, 0usize)` into a `Ref` target, then writes `*m = i` while a forked task reads `c.a`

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
// The loop body is checked until its state is stable, so the built-in site is checked more than once: its operand's mark (`Ctx::builtin_operands`) is made for the site's check only and cleared after it (`unmark_builtin`), or a later check of the same site finds the mark already made and judges no operand (decision 7736; survivor 8 of the 836c47e3..883364ec pass, accepted that way). Unchecked, data-race reports the write. Neighbour: A-handle-mut-array-replace-spawn-loop.
//~ ERROR W-Type @71
//~ UNCHECKED violation data-race
struct Node: forget copy { a: Array[2] Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let ar = arena[al]();
    let c = alloc_ref(ar, Node { a: [1, 2] });
    let d = c;
    let i = 0;
    with t = Exec[th](slots[al]()) {
        loop {
            if i == 2 { break } else { () };
            let m = array_mut(&mut d.a, 0usize);
            with s = Scope[t](t.open()) { s.fork(|| -> Unit { let y = array_get(&c.a, 0usize); () }); t.yield_now(); *m = i };
            i = i +% 1
        }
    };
    0
}
