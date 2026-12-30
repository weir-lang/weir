// corpus.md §5.S.1 A-spawn-callback-leaves-task-entering-capability-of-another-arena ✅ R-Spawn: a callback given an executor and a capability leaves a task that enters it, beside a write of another arena than that views (value 9)
// Control of R-spawn-callback-leaves-task-entering-given-capability.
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
effect Peek { tail op peek() -> Int; }
handler S(v: &Node) for Peek shared { tail peek() { (*self.v).v } }
// --- case ---
fn run<q: region>[p: Peek portable, al: Alloc](y: Ref[q] Node, g: fn[t: Tasks inside(c), c: Peek portable]() -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        g[t, p]();
        t.yield_now();
        y.v = 9
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let n = Node { v: 3 };
    with s = S(&n) { run[s, al](y, fn[t: Tasks inside(c), c: Peek portable] || -> Unit { t.spawn(|| -> Unit { let n = c.peek(); () }) }) };
    y.v
}
