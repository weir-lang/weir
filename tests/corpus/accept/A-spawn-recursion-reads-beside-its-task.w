// corpus.md §5.S.1 A-spawn-recursion-reads-beside-its-task ✅ R-Spawn: a function that runs itself beside its task reads the node that task's capability views (value 1)
// Control of R-spawn-recursion-enters-beside-its-write.
//~ OUTCOME value 1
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
fn rec<q: region>[f: Peek, al: Alloc](y: Ref[q] Node, n: Int) -> Unit {
    if n == 0 {
        let m = y.v;
        ()
    } else {
        with t = Loose(slots[al]()) {
            t.spawn(|| -> Unit { let n = f.peek(); () });
            t.yield_now();
            rec[f, al](y, n -% 1)
        }
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rec[s, al](y, 2) };
    y.v
}
