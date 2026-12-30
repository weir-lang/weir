// corpus.md §5.S.1 R-spawn-recursion-by-closure-with-its-executor ❌ R-Spawn: a function runs itself from a closure given the executor that a helper installs, beside a task whose capability views what it writes
// No unit of the circle has an executor but by its closure (R-Spawn clause 28, decision 17116).
//~ ERROR R-Spawn @45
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
fn wi[al: Alloc](g: fn[t: Tasks inside(captures)]() -> Unit) -> Unit { with t = Loose(slots[al]()) { g[t]() } }
fn rec<q: region>[f: Peek, al: Alloc](y: Ref[q] Node, n: Int) -> Unit {
    if n == 0 {
        y.v = 9
    } else {
        wi[al](fn[t: Tasks inside(captures)] || -> Unit {
            t.spawn(|| -> Unit { let n = f.peek(); () });
            t.yield_now();
            rec[f, al](y, n -% 1)
        })
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rec[s, al](y, 1) };
    y.v
}
