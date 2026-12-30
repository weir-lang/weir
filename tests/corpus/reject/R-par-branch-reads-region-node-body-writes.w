// corpus.md §5.R.2 R-par-branch-reads-region-node-body-writes ❌ R-Spawn: a branch of a `par` in `finally` reads a node of a region by a field, beside the branch that resumes the body, which writes it
// The loan of `&*y` is of no storage the body's write by `y` ends, unlike a local's (R-par-self-field-borrow-body-write), so clause 21 of R-Spawn judges it (decision 17102).
//~ ERROR R-Spawn @38
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
struct Node: forget copy { v: Int }
handler Par[th: Threads](s: Slots[Unit, once], v: &Node) for Tasks shared strict cross {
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
                let n = (*self.v).v;
                ()
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
fn main[al: Alloc, th: Threads]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    with t = Par[th](slots[al](), &*y) { t.yield_now(); y.v = 9 };
    y.v
}
