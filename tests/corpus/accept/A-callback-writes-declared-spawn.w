// corpus.md §5.V A-callback-writes-declared-spawn ✅ R-Spawn clause 22: a generic `position` over `Buf<Entry>` (each entry owning a `Buf<u8>`) beside a task reading the table (decision 870; formerly R-Spawn, research/stdlib.md G12)
// kvd's `Table::find` through `std::buf`'s `position`, in Core W. A callback's closure is typed by its parameter types, so `p(&v[i])` writes what `&T` names through handles, `type T`, not the storage the argument reaches (the raw storage of `v` in `_`); `find` instantiates `T` with `Entry`, whose handles reach nothing (its `Buf<u8>` is raw storage it owns). So neither publishes "writes regions _", and the task reading `b` beside the search is no race: `go` forks it on a `Scope` it installs, and runs as a task itself. Value 1.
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
//~ OUTCOME value 1
//~ EVERY value 1
struct Entry: destruct { key: u8, val: Buf<u8>[home] }
struct R: forget { v: usize }
fn position<T>(v: &Buf<T>[_], p: fn(&T) -> Bool) -> Option<usize> {
    for i in 0usize..v.len { if i < v.len { if p(buf_ref<T>(v, i)) { return Some<usize>(i) } else { () } } else { () } };
    None<usize>()
}
fn find(t: &Buf<Entry[_]>[_], key: u8) -> Option<usize> {
    position<Entry[_]>(t, |e: &Entry[_]| -> Bool { e.key == key })
}
fn go[t: Tasks portable migrates cross](b: &Buf<Entry[_]>[_]) -> usize {
    with n = Scope[t](t.open()) {
        n.fork(|| -> Unit { let s = b.len; });
        match find(b, 7u8) { Some(i) => i, None => 9usize }
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> usize {
    let b: Buf<Entry[_]>[_] = buf_with_capacity<Entry[_]>[al](2usize);
    buf_push<Entry[_]>[al](&mut b, Entry { key: 3u8, val: buf_with_capacity<u8>[al](1usize) });
    buf_push<Entry[_]>[al](&mut b, Entry { key: 7u8, val: buf_with_capacity<u8>[al](1usize) });
    let r = R { v: 0usize };
    with t = Exec[th](slots[al]()) {
        let rr = &mut r;
        t.spawn(move(rr) || -> Unit { (*rr).v = go[t](&b) });
        ()
    };
    destroy[fr] b;
    r.v
}
