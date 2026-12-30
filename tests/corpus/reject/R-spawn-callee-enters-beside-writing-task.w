// corpus.md §5.S.1 R-spawn-callee-enters-beside-writing-task ❌ R-Spawn: a callee enters a capability beside its task, which writes what that views by the glue of a value moved into it
// The mirror: the task writes and `rw` reads, so `f` need not be `portable` (R-Spawn clause 28).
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
struct D: destruct { r: Ref[home] Node } drop { let r = self.r; r.v = 9 }
fn rw<q: region>[f: Peek, al: Alloc](d: D[q]) -> Unit {
    with t = Loose(slots[al]()) {
        t.spawn(move(d on_abort { destroy d }) || -> Unit { destroy d; () });
        t.yield_now();
        let n = f.peek(); ()
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, al](D { r: y }) };
    y.v
}
