// corpus.md §5.S.1 A-spawn-callback-leaves-task-callee-writes-after ✅ R-Spawn: a callback given an executor leaves a task that reads a node, which the callee writes once the executor ended (value 9)
// Control of R-spawn-callback-leaves-task-callee-writes.
//~ OUTCOME value 9
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Loose(s: Slots[Unit, once]) for Tasks shared cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
fn run<q: region>[al: Alloc](y: Ref[q] Node, g: fn[t: Tasks inside(captures)]() -> Unit) -> Unit {
    with t = Loose(slots[al]()) { g[t](); t.yield_now() };
    y.v = 9
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    run[al](y, fn[t: Tasks inside(captures)] || -> Unit { t.spawn(|| -> Unit { let n = y.v; () }) });
    y.v
}
