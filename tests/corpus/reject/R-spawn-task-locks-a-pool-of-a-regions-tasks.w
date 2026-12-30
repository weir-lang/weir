// corpus.md §5.K.17 R-spawn-task-locks-a-pool-of-a-regions-tasks ❌ R-Spawn: a task locks a mutex of a pool that a handler of the code's own thread backs, by a copy of a borrow (decision 16993)
//~ ERROR R-Spawn @25
//~ UNCHECKED violation migration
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
            let z_w = q;
            l.with_lock(&* z_w, |p: &mut Pool| -> Unit {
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
