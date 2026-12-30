// corpus.md §5.S.1 R-spawn-callback-called-twice-beside-its-task ❌ R-Spawn: a callback given an executor writes a node and leaves a task that reads it, and is called again
// The second call writes beside the first one's task: `calls g beside a task while writing by a call of g` (R-Spawn clause 28, decision 17100).
//~ ERROR R-Spawn @37
//~ UNCHECKED violation data-race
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
    run[al](fn[t: Tasks inside(captures)] || -> Unit { y.v = 9; t.spawn(|| -> Unit { let n = y.v; () }); t.yield_now() });
    y.v
}
