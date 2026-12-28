// corpus.md §5.K.4 A-owned-struct-moved-into-task ✅ R-Held: a struct owning its home, a bare arena, and two `Arc` clones of the struct go into tasks that may run elsewhere, which write what they own alone and read what they share
// The task depended on the local each was moved out of (R-Escape clause 15, decision 16800).
//~ OUTCOME value 14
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
struct P: forget copy { x: Int }
struct WA: forget { r: Ref[home] P, a: Arena }
fn main[th: Threads, al: Alloc]() -> Int {
    let o1 = atomic<Int>(0); let o2 = atomic<Int>(0); let o3 = atomic<Int>(0); let o4 = atomic<Int>(0);
    let a = arena[al](); let r = alloc_ref(a, P { x: 2 }); let w = WA { r: r, a: a };
    let b = arena[al]();
    let c = arena[al](); let s = alloc_ref(c, P { x: 1 }); let y = WA { r: s, a: c }; let v = arc[al](y); let u = arc_clone(&v);
    with t = Exec[th](slots[al]()) {
        t.spawn(move(w) || -> Unit { (*w.r).x = 5; atomic_store(&o1, (*w.r).x, (SeqCst)) });
        t.spawn(move(b) || -> Unit { let r = alloc_ref(b, 7); atomic_store(&o2, *r, (SeqCst)) });
        t.spawn(move(v on_abort { destroy[al] v }) || -> Unit { atomic_store(&o3, (*(*v).r).x, (SeqCst)); destroy[al] v });
        t.spawn(move(u on_abort { destroy[al] u }) || -> Unit { atomic_store(&o4, (*(*u).r).x, (SeqCst)); destroy[al] u })
    };
    atomic_load(&o1, (SeqCst)) +% atomic_load(&o2, (SeqCst)) +% atomic_load(&o3, (SeqCst)) +% atomic_load(&o4, (SeqCst))
}
