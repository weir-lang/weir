// corpus.md §5.R.6 A-io-sys-run-sleepers-wake-in-deadline-order ✅ R-Sys clauses 2 and 7, §4 device clock: three threads that sleep 3, 1 and 2 µs, two under `sys_run` and one under `sys_run_in`, wake in deadline order, each taking the next rank, whichever started first, as time passes only when no thread can run; natively on the simulated device as well, threaded and serialised, where the last running thread that blocks or ends makes the earliest sleep due (decision 5405)
// Branch 0 runs first and sleeps longest: its rank is 2, branch 1's 0, branch 2's 1. A `device`
// choice may fire a sleep early, so other paths end otherwise.
//~ OUTCOME value 201
effect Nop {
    tail op nop() -> Unit;
}
handler Sleepers[sy: Sys, th: Threads](s: Slots[Unit, once], n: &Atomic[Int], got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..3 {
            if i == 0 {
                sys_run[sy](op_timeout(3000));
                let r = fetch_add(self.n, 1, SeqCst);
                let o = fetch_add(self.got, 100 *% r, SeqCst);
                ()
            } else if i == 1 {
                match sys_run_in[sy](self.s, op_timeout(1000)) {
                    Some(u) => {
                        let r = fetch_add(self.n, 1, SeqCst);
                        let o = fetch_add(self.got, 10 *% r, SeqCst);
                        ()
                    },
                    None => ()
                }
            } else {
                sys_run[sy](op_timeout(2000));
                let r = fetch_add(self.n, 1, SeqCst);
                let o = fetch_add(self.got, r, SeqCst);
                ()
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
