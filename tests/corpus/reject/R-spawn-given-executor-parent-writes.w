// corpus.md §5.S.1 R-spawn-given-executor-parent-writes ❌ R-Spawn: a closure starts a task on an executor it is given, and writes the storage the task reads
// As R-spawn-closure-given-executor-writes with no capability between: the closure's type does not say `local` (R-Spawn clause 14).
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
effect Peek { tail op peek() -> Int; }
handler S(v: &Node) for Peek shared { tail peek() { (*self.v).v } }
// --- case ---
fn run[al: Alloc](g: fn[t: Tasks inside(captures)]() -> Unit) -> Unit { with t = Loose(slots[al]()) { g[t]() } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    run[al](fn[t: Tasks inside(captures)] || -> Unit {
        t.spawn(|| -> Unit { let n = y.v; () });
        t.yield_now();
        y.v = 9
    });
    y.v
}
