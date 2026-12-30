// corpus.md §5.S.1 A-spawn-callback-leaves-tasks-that-read ✅ R-Spawn: a callback given an executor leaves a task that reads a node and reads it itself, and is called twice (value 1)
// Control of R-spawn-callback-called-twice-beside-its-task: neither call writes.
//~ OUTCOME value 1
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
fn run[al: Alloc](g: fn[t: Tasks inside(captures)]() -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        g[t]();
        g[t]()
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    run[al](fn[t: Tasks inside(captures)] || -> Unit { t.spawn(|| -> Unit { let n = y.v; () }); let m = y.v; () });
    y.v
}
