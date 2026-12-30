// corpus.md §5.S.1 R-spawn-recursion-by-an-executor-that-includes ❌ R-Spawn: a function given an executor whose effect includes the one with `spawn` runs itself beside its task, whose capability views what it writes
// R-spawn-recursion-by-closure-with-its-executor by such an executor (decision 17119).
//~ ERROR R-Spawn @45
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
effect Peek { tail op peek() -> Int; }
handler S(v: &Node) for Peek shared { tail peek() { (*self.v).v } }
// --- case ---
fn rec<q: region>[t: More inside(f), f: Peek portable, al: Alloc](y: Ref[q] Node, n: Int) -> Unit {
    if n == 0 {
        y.v = 9
    } else {
        t.more();
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        rec[t, f, al](y, n -% 1)
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { with t = Loose(slots[al]()) { rec[t, s, al](y, 1) } };
    y.v
}
