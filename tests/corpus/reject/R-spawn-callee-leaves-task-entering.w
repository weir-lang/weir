// corpus.md §5.S.1 R-spawn-callee-leaves-task-entering ❌ R-Spawn: a callee leaves a task that enters its capability on the executor it was given, and its caller writes what that views
// The callee's bound says `t: inside(f)`: the task holds `s` until `t`'s `with` ends (R-Held clause 10), and is one that runs beside the write (R-Spawn clause 14).
//~ ERROR R-Spawn @38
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
fn start[f: Peek, t: Tasks]() -> Unit { t.spawn(|| -> Unit { let n = f.peek(); () }) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) {
        with t = Loose(slots[al]()) {
            start[s, t]();
            t.yield_now();
            y.v = 9
        }
    };
    y.v
}
