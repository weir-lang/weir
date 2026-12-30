// corpus.md §5.S.1 R-spawn-box-leaves-task-entering-given-capability ❌ R-Spawn: a `dyn` box is given an executor and a capability it has that one inside, and leaves a task that enters it beside the callee's write
// R-spawn-callback-leaves-task-entering-given-capability by a box.
//~ ERROR R-Spawn @41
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
fn run<q: region>[al: Alloc { alloc: tail }, p: Peek portable](y: Ref[q] Node, g: &Box[_] dyn & fn[t: Tasks inside(c), c: Peek portable, al: Alloc { alloc: tail } portable]() -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        g[t, p, al]();
        t.yield_now();
        y.v = 9
    }
}
fn main[al: Alloc { alloc: tail }, fr: Free]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let b = dyn[al] & fn[t: Tasks inside(c), c: Peek portable, al: Alloc { alloc: tail } portable] || -> Unit { t.spawn(|| -> Unit { let n = c.peek(); () }) };
    with s = S(&*y) { run[al, s](y, &b) };
    destroy b;
    y.v
}
