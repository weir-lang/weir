// corpus.md §5.K.59 A-unwind-nested-guards-child-joined-once ✅ R-Escape: a task of a scope in the inner of two guarded blocks is joined once, where the abort ends its scope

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
// An abort from `maybe[c]()` ends the inner guarded block, its scope joining its task while `b` is owned, then ends `b`; the outer guard's blocks and the abort's target find the task gone, so they do not join it again over its ended `b` (`unwind`). Value 0. (kills `src/check/edges.rs:1137:20: replace state.get(c) && let Some(lost) = self.joined(ctx, &state, c) with (let Some(lost) = self.joined(ctx, &state, c)) [logical.and_remove_left]`, `src/check/edges.rs:1163:16: replace ctx.locals[c].level > t && state.get(c) with (ctx.locals[c].level > t) [logical.and_remove_right]`, pinned on the `NurseryOn` child this was ported from; the `Spawn` stack is gone)
//~ OUTCOME value 0
//~ EVERY value 0
handler Catch for Throw { raise throw(m: Str) { () } }
struct P: forget { x: Int }
fn maybe[t: Throw]() -> Unit { if coin() { t.throw("x") } else { () } }
fn main[th: Threads, a: Alloc]() -> Int {
    with t = Exec[th](slots[a]()) {
        with c = Catch {
            { { let b = P { x: 0 }; with n = Scope[t](t.open()) { n.fork(|| -> Unit { let y = b.x; () }); maybe[c]() } } on_abort {}; () } on_abort {};
        };
        ()
    };
    0
}
