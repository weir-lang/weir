// corpus.md §5.V A-held-inner-closure-task-captures-outer-parameter ✅ R-Held: a closure given an executor hands it a task that borrows what the parameter of the closure around it points to (value 0)
// Control of R-held-closure-task-captures-its-parameter: that is bound outside the literal.
//~ OUTCOME value 0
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
fn run[al: Alloc](g: fn[t: Tasks inside(captures)]() -> Unit) -> Unit { with t = Loose(slots[al]()) { g[t]() } }
fn lends(g: fn(&Node) -> Unit) -> Unit {
    let n = Node { v: 1 };
    g(&n)
}
fn main[al: Alloc]() -> Int {
    lends(|n: &Node| -> Unit { run[al](fn[t: Tasks inside(captures)] || -> Unit { t.spawn(|| -> Unit { let m = n.v; () }) }) });
    0
}
