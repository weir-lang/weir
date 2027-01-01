// corpus.md §5.W.10 A-fork-join-let-closure-threads ✅ R-Spawn: a let-bound closure handed to a scope after another child
// The second task's writes are checked against the running first task where it is handed on, by element range. A `held` argument is a closure literal (R-Held clause 4), so the let-bound closure is moved into the second task's literal, which calls it; the views it borrows are made before the scope, so they outlive its join.
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::slice_mut as buf_slice_mut};
use std::slice::{index_mut as slice_ref_mut};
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
fn fill(s: &mut Slice Int, x: Int) -> Unit {
    let i = 0usize;
    loop {
        if i < s.len {
            let e = slice_ref_mut<Int>(&mut *s, i);
            *e = x;
            i = add_proved(i, 1usize);
        } else { break }
    }
}
fn halves[t: Tasks portable migrates cross](v: &mut Buf<Int>) -> Unit {
    let n = v.len;
    let m = div_proved(n, 2usize);
    if m <= n { () } else { return () };
    let lo = buf_slice_mut<Int>(&mut *v, 0usize, m);
    let hi = buf_slice_mut<Int>(&mut *v, m, n);
    let c2 = || -> Unit { fill(hi, 2) };
    with ns = Scope[t](t.open()) {
        ns.fork(|| -> Unit { fill(lo, 1) });
        ns.fork(move(c2) || -> Unit { c2() })
    }
}
fn main[th: Threads, a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    buf_push<Int>[a](&mut v, 0);
    with t = Exec[th](slots[a]()) { halves[t](&mut v) };
    let r = if 3usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 3usize) } else { 0 };
    destroy[f] v;
    r
}
