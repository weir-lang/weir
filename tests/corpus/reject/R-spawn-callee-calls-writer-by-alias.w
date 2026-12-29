// corpus.md §5.S.1 R-spawn-callee-calls-writer-by-alias ❌ R-Spawn: a callee calls a callback beside its task, which writes by a copy of the handle that the entered capability views through
// R-Loan compares the locals the two hold, and `z` is none of `s`'s: `enters f beside a task while writing by a call of w` (R-Spawn clause 28).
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
fn rw[f: Peek, al: Alloc](w: fn() -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        w()
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let z = y;
    with s = S(&*y) { rw[s, al](|| -> Unit { z.v = 9 }) };
    y.v
}
