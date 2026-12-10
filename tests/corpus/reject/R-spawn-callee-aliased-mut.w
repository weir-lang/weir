// corpus.md §5.S.1 R-spawn-callee-aliased-mut ❌ R-Loan

// `f(r: &Int, m: &mut Int)` shares `*r` with a task and, after suspending on its executor so that the second worker runs it beside the task, writes `*m`; `f(&b, p)` with `p = &mut b` hands it a writer and a reader of `b` (decision 150). Unchecked: violation data-race.
//~ ERROR R-Loan @40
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
fn f[th: Threads, al: Alloc](r: &Int, m: &mut Int) -> Unit {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let y = *r; () });
        t.yield_now();
        *m = 1
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let b = 0;
    let p = &mut b;
    f[th, al](&b, p);
    b
}
