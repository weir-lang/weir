// corpus.md §5.K.78 R-spawn-par-branch-shared-mut-closure ❌ R-Par, R-Spawn: R-spawn-par-branch-shared-mut with the hand-over inside a closure the branch calls by name
// The closure runs at its call, in the branch, so its task is a branch's task too (decision 762; accepted at bcae3d01). Its write is the branch's: a closure body created in a branch is judged under what the branches share, wherever it runs (R-Par, decision 779). The let-bound closure holds the task's record from its literal on (R-Held clause 5), and its call uses what the task writes (R-Spawn). Data-race monitor.
//~ ERROR R-Par @39
//~ ERROR R-Spawn @39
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
                let f = || -> Unit { c.spawn(|| -> Unit { *m = 1; }); }; f();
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
