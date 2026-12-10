// corpus.md §5.K.203 A-io-sleep-cancelled-not-due ✅ R-Sys clauses 2 and 7, §4 device clock: a sleeper whose `sys_run_in` wait a cancel request ended resumes without passing time when another sleeper's deadline comes first, so a sleep it starts after counts from the clock as it was
// (kills `src/interp/sched.rs:247:42: replace match guard self.due(j, until) with true in M<'a, 'p, 't>::load`; decision 6253) Branch 0 sleeps 1 ms under `sys_run_in`, branch 1 5 µs under `sys_run`, and branch 2 requests a cancel of the table's waits. Branch 0 is runnable then (its cancel was requested) but not due (branch 1's deadline is earlier), so its wait answers `None` and the clock stays at 0: its next sleep of 1 µs is due first and takes rank 0, branch 1 rank 1 (`value 1`). Had the scheduler's clock moved to branch 0's 1 ms deadline, that sleep would wake after branch 1's (`value 10`, or `value 110` with the wait completing). A `device` choice may fire a sleep early, so other paths end otherwise.
//~ OUTCOME value 1
effect Nop {
    tail op nop() -> Unit;
}
handler Sleepers[sy: Sys, th: Threads](s: Slots[Unit, once], n: &Atomic[Int], got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..3 {
            if i == 0 {
                match sys_run_in[sy](self.s, op_timeout(1000000)) {
                    Some(u) => { let o = fetch_add(self.got, 100, SeqCst); () },
                    None => ()
                };
                sys_run[sy](op_timeout(1000));
                let r = fetch_add(self.n, 1, SeqCst);
                let o = fetch_add(self.got, 10 *% r, SeqCst);
                ()
            } else if i == 1 {
                sys_run[sy](op_timeout(5000));
                let r = fetch_add(self.n, 1, SeqCst);
                let o = fetch_add(self.got, r, SeqCst);
                ()
            } else {
                slot_cancel_all[sy](self.s)
            }
        };
        slot_drop(self.s)
    }
}
fn main[sy: Sys, th: Threads, al: Alloc]() -> Int {
    let n = atomic(0);
    let got = atomic(0);
    with sl = Sleepers[sy, th](slots[al](), &n, &got) { sl.nop() };
    atomic_load(&got, SeqCst)
}
