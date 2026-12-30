// corpus.md §5.R.2 R-par-branch-enters-capability-body-writes ❌ R-Spawn: a branch of a `par` in `finally` enters a capability of the handler beside the branch that resumes the body, which writes what that views
// What an instance that runs beside its body enters is a line of `rw`'s: `enters f beside a task while writing q` (R-Spawn clauses 21 and 28, decision 17102).
//~ ERROR R-Spawn @43
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
struct Node: forget copy { v: Int }
effect Peek { tail op peek() -> Int; }
handler S(v: &Node) for Peek shared { tail peek() { (*self.v).v } }
handler Par[g: Peek, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else {
                        break
                    }
                }
            } else {
                let n = g.peek();
                ()
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
fn rw<q: region>[f: Peek, al: Alloc, th: Threads](y: Ref[q] Node) -> Unit {
    with t = Par[f, th](slots[al]()) { t.yield_now(); y.v = 9 }
}
fn main[al: Alloc, th: Threads]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with s = S(&*y) { rw[s, al, th](y) };
    y.v
}
