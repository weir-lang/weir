// corpus.md §5.K.103 R-spawn-par-closure-literal-callee-child ❌ R-Par: R-spawn-par-branch-shared-mut with the hand-over inside a closure literal the branch hands to a callee
// The literal is judged where it is written, and that check knows what the enclosing branches share: the task's write is the branch's (decision 779), which is R-Par's alone since decision 783 (R-Spawn clause 19 asked it again of the capture, decision 765). Data-race monitor.
//~ ERROR R-Par @43
//~ UNCHECKED violation data-race
effect E {
    tail op go() -> Unit;
}
fn call(f: fn() -> Unit) -> Unit {
    f()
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
                call(|| -> Unit {
                    c.spawn(|| -> Unit {
                        *m = 1;
                    });
                });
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
