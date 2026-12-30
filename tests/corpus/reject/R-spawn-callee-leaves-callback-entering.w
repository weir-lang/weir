// corpus.md §5.S.1 R-spawn-callee-leaves-callback-entering ❌ R-Spawn: a callee leaves a task that calls a closure entering a capability, and its caller writes what that views
// The task `sp` leaves on `t` holds what the closure does, `f` too (R-Held clause 10, R-Spawn clause 28, decision 17100).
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
fn sp[t: Tasks inside(w)](w: fn() -> Unit portable) -> Unit { t.spawn(|| -> Unit { w() }) }
fn rw<q: region>[f: Peek, al: Alloc](y: Ref[q] Node) -> Unit {
    with t = Loose(slots[al]()) {
        sp[t](|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        y.v = 9
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, al](y) };
    y.v
}
