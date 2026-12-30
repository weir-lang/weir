// corpus.md §5.S.1 R-spawn-closure-given-executor-writes ❌ R-Spawn: a closure starts a task on an executor it is given, and writes what the capability the task enters views
// The closure's type says nothing of `t` but that it outlives the captures, so it may be `cross` (R-Spawn clauses 18 and 28).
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
fn run[al: Alloc](g: fn[t: Tasks inside(captures)]() -> Unit) -> Unit { with t = Loose(slots[al]()) { g[t]() } }
fn mid<q: region>[f: Peek, al: Alloc](y: Ref[q] Node) -> Unit {
    run[al](fn[t: Tasks inside(captures)] || -> Unit {
        t.spawn(|| -> Unit { let n = f.peek(); () });
        t.yield_now();
        y.v = 9
    })
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { mid[s, al](y) };
    y.v
}
