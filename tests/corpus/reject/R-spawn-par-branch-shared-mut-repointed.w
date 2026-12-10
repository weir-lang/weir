// corpus.md §5.K.80 R-spawn-par-branch-shared-mut-repointed ❌ R-Par, R-Escape: R-spawn-par-branch-shared-mut with the branch repointing the shared `&mut` at a branch local before its task captures it
// Written to kill a mutant of `spawn_check`'s test of what the branches share (decision 769's gate); that test is gone (decision 783): the task is the branch's code, its body judged under what the branches share. `r` is declared before the `par`, so the branches share it, and writing `r` is R-Par, as is the task's write through it; the branch-local borrow outlives `y` (R-Escape). Data-race monitor: the branches write `r` at once.
//~ ERROR R-Escape @40
//~ ERROR R-Par @40
//~ ERROR R-Par @42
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
        let r = &mut x;
        par[th] i in 0..2 {
            let y = 0;
            r = &mut y;
            with c = Exec[th](slots[al]()) {
                c.spawn(|| -> Unit { *r = 1; });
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
