// corpus.md §5.S.1 R-spawn-recursion-enters-beside-its-write ❌ R-Spawn: two functions that run each other: one hands over a task entering a capability, the other writes what that views
// `main` calls the one that writes, whose line comes from the other (R-Spawn clause 28, decision 17103).
//~ ERROR R-Spawn @43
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
fn tasks<q: region>[f: Peek, al: Alloc](y: Ref[q] Node, n: Int) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        writes[f, al](y, n)
    }
}
fn writes<q: region>[f: Peek, al: Alloc](y: Ref[q] Node, n: Int) -> Unit {
    if n == 0 { y.v = 9 } else { tasks[f, al](y, n -% 1) }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { writes[s, al](y, 2) };
    y.v
}
