// corpus.md §5.R.8 R-held-task-callee-throw-outside ❌ R-Held: a task calls a function that throws through the handler outside it
// `raise_it`'s summary says it aborts through `t.throw`, a `raise` op (R-Call): the task takes that A edge to a handler that is not its executor, R-Held where it arises, at the call (clause 8; R-Spawn clause 23 for a `spawn_local` child before, decision 6170).
//~ ERROR R-Held @32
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
handler Fail for Throw<Int> { raise throw(e: Int) { e } }
fn raise_it[t: Throw<Int>]() -> Unit { t.throw(3) }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Fail {
        with x = Exec[th](slots[al]()) { x.spawn(|| -> Unit { raise_it[t]() }) };
        1
    }
}
