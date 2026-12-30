// corpus.md §5.V R-held-closure-task-captures-its-parameter ❌ R-Escape: a closure given an executor inside what it captured hands it a task that borrows what the closure's own parameter points to, which ends before the executor does
// `inside(captures)` names what is bound outside the literal: whoever calls the closure lends its parameter, for the call alone (R-Held clause 10, decision 17118).
//~ ERROR R-Escape @35
//~ UNCHECKED violation cont-capture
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
fn run[al: Alloc](g: fn[t: Tasks inside(captures)](&Node) -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        let n = Node { v: 1 };
        g[t](&n)
    }
}
fn main[al: Alloc]() -> Int {
    run[al](fn[t: Tasks inside(captures)] |n: &Node| -> Unit { t.spawn(|| -> Unit { let m = n.v; () }) });
    0
}
