// corpus.md §5.K.78 R-spawn-par-branch-shared-mut-alias ❌ R-Par, R-Spawn: R-spawn-par-branch-shared-mut-closure with the shared borrow moved into a closure-local first, which the task captures
// Whether the task's write is of storage the branches share is what it reaches, not its binder (decision 762; found by the attempt's fuzzer run, WEIR_MUT_SEED=7620762 mutant 17192). The write is the branch's: a closure body created in a branch is judged under what the branches share, wherever it runs (decision 779); the call of `f`, which may write through the shared borrow, is R-Par too. The let-bound closure holds the task's record from its literal on (R-Held clause 5), so its uses of `m`, `mza1` and `f` meet what the task writes (R-Spawn). Data-race monitor.
//~ ERROR R-Par @46
//~ ERROR R-Par @49
//~ ERROR R-Spawn @44
//~ ERROR R-Spawn @45
//~ ERROR R-Spawn @46
//~ ERROR R-Spawn @49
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
handler H[th: Threads, al: Alloc] for E shared cross {
    tail go() {
        let x = 0;
        let m = &mut x;
        par[th] i in 0..2 {
            with c = Exec[th](slots[al]()) {
                let f = || -> Unit {
                    let mza1 = m;
                    c.spawn(|| -> Unit {
                        *mza1 = 1;
                    });
                };
                f();
                ()
            }
        };
        ()
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with e = H[th, al] {
        e.go();
        0
    }
}
