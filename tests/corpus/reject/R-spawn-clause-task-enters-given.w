// corpus.md §5.S.1 R-spawn-clause-task-enters-given ❌ R-Escape: a clause hands the executor it was given a task that enters another capability it was given
// The handler's instance may end before the executor's `with`, and whoever installs it is told of no task: R-Escape (R-Held clause 10). Its caller writes what the task reads.
//~ ERROR R-Escape @31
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
effect Go { tail op go() -> Unit; }
handler H[f: Peek, t: Tasks]() for Go { tail go() { t.spawn(|| -> Unit { let n = f.peek(); () }) } }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) {
        with t = Loose(slots[al]()) {
            with h = H[s, t]() { h.go() };
            t.yield_now();
            y.v = 9
        }
    };
    y.v
}
