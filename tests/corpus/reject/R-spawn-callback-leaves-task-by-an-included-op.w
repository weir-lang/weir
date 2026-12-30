// corpus.md §5.S.1 R-spawn-callback-leaves-task-by-an-included-op ❌ R-Spawn: a callback given an executor whose effect includes the one with `spawn` leaves a task that reads what the callee then writes
// The op that takes the task is of an effect that the executor's includes (R-Cap inclusion, R-Spawn clause 28, decision 17119).
//~ ERROR R-Spawn @41
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
effect More : Tasks { tail op more() -> Unit; }
handler Loose(s: Slots[Unit, once]) for More shared cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail more() { () }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct Node: forget copy { v: Int }
// --- case ---
fn run<q: region>[al: Alloc](y: Ref[q] Node, g: fn[t: More inside(captures)]() -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        t.more();
        g[t]();
        t.yield_now();
        y.v = 9
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    run[al](y, fn[t: More inside(captures)] || -> Unit { t.spawn(|| -> Unit { let n = y.v; () }) });
    y.v
}
