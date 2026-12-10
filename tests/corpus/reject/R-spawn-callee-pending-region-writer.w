// corpus.md §5.K.23 R-spawn-callee-pending-region-writer ❌ R-Spawn, R-Escape
// A task writes `r.v` through the handle it captures while `f(r)`, a callee given the executor, hands over a task reading `x.v` and suspends, so the two run beside each other. A task's footprint carries the regions its body writes (`handed`, decision 310): R-Spawn at the writer's hand-over. `f`'s own hand-over is R-Escape: its task holds a copy of a handle into its region parameter `q`, which may end before its caller's executor runs the task (R-Held clause 10, decision 13230).
//~ ERROR R-Escape @32
//~ ERROR R-Spawn @39
//~ UNCHECKED violation data-race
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
struct Node: forget copy { v: Int }
fn f<q: region>[t: Tasks](x: Ref[q] Node) -> Unit {
    t.spawn(|| -> Unit { let y = x.v; () });
    t.yield_now()
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { r.v = 5; () });
        f[m](r)
    };
    r.v
}
