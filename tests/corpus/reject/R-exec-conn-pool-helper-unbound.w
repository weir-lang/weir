// corpus.md §5.R.5 R-exec-conn-pool-helper-unbound ❌ R-Bound

// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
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
// A-exec-conn-pool-helper without `portable` on `db`. R-Migrate in `serve`'s body has two facts: the migration point (cause `ex`'s `any`) and `db`'s non-portable token (cause `db`'s `portable`). Blame takes the event fact (core.md R-Bound clause 26), so `serve` infers `ex: any`, which no `strict` executor satisfies: R-Bound at both calls, though `ConnPool` is portable. Static only: every run ends `value 3`. As A-exec-conn-pool-helper without `portable` on `db`: blame takes R-Migrate's event fact (the migration point, caused by `ex`'s `any`) before its state fact (`db`'s `portable`), so `serve` infers `ex: any`, which `Pool` does not satisfy.
//~ ERROR R-Bound @65
//~ ERROR R-Bound @66
effect Log { tail op log(m: Str) -> Unit; }
handler Trace for Log shared { tail log(m: Str) { event(m) } }
effect Conns { tail op get() -> Int; tail op put(c: Int) -> Unit; }
handler ConnPool[lg: Log, a: Alloc](next: Atomic[Int], open: Atomic[Int]) for Conns shared {
    tail get() { alloc_raw<Int>[a](1usize); let o = fetch_add(&self.open, 1, SeqCst); lg.log("get"); fetch_add(&self.next, 1, SeqCst) }
    tail put(c: Int) { let o = fetch_add(&self.open, 0 -% 1, SeqCst); lg.log("put") }
}
fn serve[db: Conns, ex: Exec](src: Int, used: &Atomic[Int]) -> Unit {
    let c = db.get();
    ex.readable(src);
    let o = fetch_add(used, c, SeqCst);
    db.put(c)
}
fn main[rx: Reactor, th: Threads, a: Alloc]() -> Int {
    let used = atomic(0);
    with lg = Trace {
        with db = ConnPool[lg, a](atomic(1), atomic(0)) {
            with ex = Pool[rx, th](slots[a]()) {
                ex.spawn(|| -> Unit { serve[db, ex](1, &used) });
                ex.spawn(|| -> Unit { serve[db, ex](2, &used) });
                ()
            }
        }
    };
    atomic_load(&used, SeqCst)
}
