// corpus.md §5.W.18 A-callback-writes-declared-dyn ✅ R-Spawn clause 22, R-Dyn clause 8: a callback and a `dyn` box each handed an element borrow of a buffer beside a task reading it (decision 870)
// The callback parameter `f` and the box `g` are typed `fn(&Entry) -> Bool`: their bodies write what `&Entry` names through handles, nothing, not the raw storage of `b` in `_` the argument reaches. Before decision 870 each call was R-Spawn against the task. `go` forks the task on a `Scope` it installs, and runs as a task itself, so the calls run beside the task on two workers. `f` is declared `portable`: `go` holds it across the scope's join, where the task may move. Value 3.
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref};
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
//~ OUTCOME value 3
//~ EVERY value 3
struct Entry: destruct { key: u8, val: Buf<u8>[home] }
struct R: forget { v: Int }
fn go[t: Tasks portable migrates cross](b: &Buf<Entry[_]>[_], f: fn(&Entry[_]) -> Bool portable, g: &Box[_] dyn fn(&Entry[_]) -> Bool) -> Int {
    with n = Scope[t](t.open()) {
        n.fork(|| -> Unit { let s = b.len; });
        if 0usize < b.len {
            let one = if f(buf_ref<Entry[_]>(b, 0usize)) { 1 } else { 0 };
            let two = if g(buf_ref<Entry[_]>(b, 0usize)) { 2 } else { 0 };
            one +% two
        } else { 0 }
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let b: Buf<Entry[_]>[_] = buf_with_capacity<Entry[_]>[al](1usize);
    buf_push<Entry[_]>[al](&mut b, Entry { key: 7u8, val: buf_with_capacity<u8>[al](1usize) });
    let g = dyn[al] |e: &Entry[_]| -> Bool { e.key == 7u8 };
    let r = R { v: 0 };
    with t = Exec[th](slots[al]()) {
        let rr = &mut r;
        t.spawn(move(rr) || -> Unit { (*rr).v = go[t](&b, |e: &Entry[_]| -> Bool { e.key == 7u8 }, &g) });
        ()
    };
    destroy[fr] g;
    destroy[fr] b;
    r.v
}
