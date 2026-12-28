// corpus.md §5.S.2 R-spawn-pool-in-a-mutex-by-a-borrow-of-the-tasks-own ❌ R-Spawn: the task locks the mutex by `q`, a local of its own that borrows it, and draws on the pool in it, whose backing `t` stays on the thread that made it
//~ ERROR R-Spawn @24
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } } };
        slot_drop(self.s)
    }
}
struct Entry: forget copy { hits: Int }
handler Trace[up: Alloc](tag: Int) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[th: Threads, al: Alloc, l: Lock]() -> Int { with t = Trace[al](0) {
    let m = mutex(pool[t]());
    with x = Exec[th](slots[al]()) {
        x.spawn(|| -> Unit {
            let q = &m;
            l.with_lock(&*q, |p: &mut Pool| -> Unit {
                let g = gen_new(*p, Entry { hits: 1 });
                ()
            })
        });
        ()
    };
    destroy m;
    1
}
}
