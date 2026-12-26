// The join orders every task's writes before the code after it, through the count alone: the
// first task's end stalls in its table backing's first `free` right after its group leave, so
// its thread releases nothing more until the body has read; the second task waits for that
// `free` to start, writes and ends last, readying the join.
// Replaces tests/native/groups.rs `group_join_orders_task_writes_tsan`.
// The executor of tests/native/groups.rs' stress and ordering programs (from the review of
// GroupNative, round r12676): the corpus' group executor with a cancel, keys and yields, 4
// workers, and the forwarding `Scope` with a `cancel` of its own group.
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op cancel(g: &Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    finally {
        loop {
            par[th] i in 0..4 {
                loop {
                    if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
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
    tail op cancel() -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    tail cancel() { t.cancel(&self.g) }
    finally { t.join(&self.g); t.close(self.g) }
}
// The first task's end stalls in the table backing's `free` (the first free of the run spins
// until the body has read), right after its group leave: its thread releases nothing more, so
// only the leave's release / the last leave's acquire orders `a`'s write before the body's read.
handler Slow[up: Alloc](frees: &Atomic[Int], done: &Atomic[Int]) for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) {
        let n = fetch_add(self.frees, 1, Relaxed);
        if n == 0 {
            let i = 0;
            loop { if atomic_load(self.done, Relaxed) == 1 { break } else if i == 200000000 { break } else { i = i +% 1 } }
        } else { () };
        up.free(p)
    }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = 0;
    let b = 0;
    let frees = atomic(0);
    let done = atomic(0);
    let out = atomic(0);
    with sb = Slow[al](&frees, &done) {
        with t = Exec[th](slots[sb]()) {
            with s = Scope[t](t.open()) {
                let ra = &mut a;
                let rb = &mut b;
                let fr = &frees;
                s.fork(move(ra) || -> Unit { *ra = 1 });
                s.fork(move(rb) || -> Unit {
                    let i = 0;
                    loop { if atomic_load(fr, Relaxed) >= 1 { break } else if i == 200000000 { break } else { i = i +% 1 } };
                    *rb = 2
                });
                ()
            };
            let o = atomic_swap(&out, a +% b, Relaxed);
            atomic_store(&done, 1, Relaxed);
            ()
        }
    };
    atomic_load(&out, SeqCst)
}

//> outcome: value 3
//> trace:
