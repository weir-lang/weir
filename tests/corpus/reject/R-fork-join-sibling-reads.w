// corpus.md §5.W.10 R-fork-join-sibling-reads ❌ R-Spawn: a forked task reads the `Buf` a sibling task writes through a sub-view
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::slice_mut as buf_slice_mut};
use std::slice::{replace_at as slice_replace, range_mut as slice_sub_mut};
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
// A task writes what its `&mut`s reach until its scope's `with` ends (decision 431); the mutation fuzzer copied a reader of `v` into a second child. Unchecked, the read races the sibling's write.
//~ ERROR R-Spawn @82
//~ ERROR R-Spawn @84
//~ UNCHECKED violation data-race
fn main[th: Threads, a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    buf_push<Int>[a](&mut v, 4);
    if 4usize <= v.len {
        let s = buf_slice_mut<Int>(&mut v, 0usize, 4usize);
        if 4usize <= s.len {
            with t = Exec[th](slots[a]()) {
                with ns = Scope[t](t.open()) {
                    let x = slice_sub_mut<Int>(&mut *s, 0usize, 2usize);
                    ns.fork(|| -> Unit {
                        if 0usize < x.len {
                            let o = slice_replace<Int>(&mut *x, 0usize, 0);
                            ()
                        } else { () }
                    });
                    ns.fork(|| -> Unit {
                        {
                            let r = if 3usize < v.len { buf_get<Int>(&v, 0usize) } else { 0 };
                            ()
                        }
                    })
                }
            }
        } else { () }
    } else { () };
    destroy[f] v;
    0
}
