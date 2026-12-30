// corpus.md §5.S.1 R-spawn-recursion-beside-the-task-of-a-helper ❌ R-Spawn: a function runs itself from a closure that a helper calls beside a task of its own, which enters a capability that views what the function writes
// The executor is in what the circle runs, not in the circle (R-Spawn clause 28, decision 17116).
//~ ERROR R-Spawn @47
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
fn wk[al: Alloc](g: fn() -> Unit portable, h: fn() -> Unit) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { g() });
        t.yield_now();
        h()
    }
}
fn rec<q: region>[f: Peek, al: Alloc](y: Ref[q] Node, n: Int) -> Unit {
    if n == 0 {
        y.v = 9
    } else {
        wk[al](|| -> Unit { let n = f.peek(); () }, || -> Unit { rec[f, al](y, n -% 1) })
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rec[s, al](y, 1) };
    y.v
}
