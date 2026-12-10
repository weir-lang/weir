// corpus.md §5.K.104 R-spawn-with-body-closure-literal-beside ❌ R-Spawn: a closure literal the executor's body hands to a callee writes, through a copy of the handle, the node a task reads beside the body
// R-spawn-canonical-run-ref-write's storage written by a closure literal: a literal handed on is judged where it is written, and that check did not know the code running beside it, so its write of `Node.v` met no reader; called by name or bound and handed on, it was R-Spawn (decision 780). The task replaces an instance's `elsewhere` child; the body suspended on the executor first. Data-race monitor.
//~ ERROR R-Spawn @44
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
struct Node: forget copy { v: Int }
fn call(f: fn() -> Unit) -> Unit {
    f()
}
fn main[th: Threads, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, Node { v: 1 });
    let r2 = r;
    with s = Exec[th](slots[al]()) {
        s.spawn(|| -> Unit {
            let x = r.v;
            if x == 5 { event("saw5") } else { event("saw0") }
        });
        s.yield_now();
        call(|| -> Unit {
            r2.v = 5;
        })
    };
    r.v
}
