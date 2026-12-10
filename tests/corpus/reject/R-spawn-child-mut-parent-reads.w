// corpus.md §5.W.10 R-spawn-child-mut-parent-reads ❌ R-Spawn: the parent reads a local a task writes through a captured `&mut`
// The mutation fuzzer moved a closure writing `*r` into a child while the parent reads `c` (decision 431); here the parent is the executor's body, which suspends on the executor first so that the second worker runs it beside the task.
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
fn main[th: Threads, al: Alloc]() -> Int {
    let c = 0;
    let r = &mut c;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            {
                let f = || -> Unit {
                    *r = 1;
                    ()
                };
                f();
                ()
            };
        });
        t.yield_now();
        let v = c;
        ()
    };
    c
}
