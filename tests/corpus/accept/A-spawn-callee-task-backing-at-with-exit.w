// corpus.md §5.K.155 A-spawn-callee-task-backing-at-with-exit ✅ R-Held: as A-spawn-task-backing-at-with-exit with the task handed over in `go`, whose bound has the `with` inside `m`: the record `main` inherits runs the pool's backing at the executor's `with` (value 1)
// Decision 13700: a task a callee hands over (R-Held clause 10) carries the backings of the argument it holds where the callee enters them (its summary's `enters_backings`), so the check enters them where the `with` that runs it is left.
//~ OUTCOME value 1
//~ EVERY value 1
// --- shared setup ---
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
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
struct Entry: forget copy { hits: Int }
handler Trace[up: Alloc](tag: Int) for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn go[x: Tasks portable migrates cross inside(m), l: Lock](m: &Mutex[Pool]) -> Unit {
    x.spawn(|| -> Unit {
        l.with_lock(m, |p: &mut Pool| -> Unit {
            let g = gen_new(*p, Entry { hits: 1 });
            ()
        })
    });
    ()
}
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    with t = Trace[al](0) {
        let m = mutex(pool[t]());
        with x = Exec[th](slots[al]()) {
            go[x, l](&m);
            ()
        };
        destroy m;
        1
    }
}
