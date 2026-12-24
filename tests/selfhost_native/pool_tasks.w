// Pools under tasks on two threads: each reads the handle its spawner made, and moves a pool of its
// own between two suspensions, whose handles it then follows on whichever thread goes on.
struct N: forget copy { v: Int }
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else { break }
            }
        };
        slot_drop(self.s)
    }
}
fn work[t: Tasks portable migrates cross, al: Alloc portable, pn: Panic portable](n: Int) -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: n });
    t.yield_now() on_abort { destroy p };
    let q = p;
    for i in 0..20 { let h = gen_new(q, N { v: i }); () };
    t.yield_now() on_abort { destroy q };
    let v = gen_get[pn](g).v;
    destroy q;
    v
}
fn main[th: Threads, al: Alloc, pn: Panic]() -> Int {
    let sum = atomic(0);
    let o = pool[al]();
    let g = gen_new(o, N { v: 100 });
    with t = Exec[th](slots[al]()) {
        for i in 0..4 {
            t.spawn(|| -> Unit {
                let v = work[t, al, pn](i) +% gen_get[pn](g).v;
                let z = fetch_add(&sum, v, SeqCst);
                ()
            })
        };
        ()
    };
    destroy o;
    atomic_load(&sum, SeqCst)
}
