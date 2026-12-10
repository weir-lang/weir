// corpus.md §5.K.78 R-spawn-par-branch-shared-mut ❌ R-Par: a task handed over in a `par` branch writes through an `&mut` the branches share; each branch's task writes it at once
// R-Spawn exempted a captured exclusive borrow that later code never names as the task's alone, but a `par` branch runs on every branch thread, so the sibling branches' tasks capture the same borrow (decision 762, found by the R-Spawn simplification attempt; accepted at bcae3d01). The task is the branch's code wherever it runs: its body is judged under what the branches share, so its write is R-Par (decision 779). Each branch installs an executor of its own. Data-race monitor.
//~ ERROR R-Par @38
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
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
handler H[th: Threads, al: Alloc]() for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            with c = Exec[th](slots[al]()) {
                c.spawn(|| -> Unit { *m = 1; });
                ()
            }
        };
        ()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with e = H[th, al]() {
        e.go();
        0
    }
}
