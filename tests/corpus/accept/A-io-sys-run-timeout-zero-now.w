// corpus.md §5.K.203 A-io-sys-run-timeout-zero-now ✅ R-Sys clause 2, §4 device clock: an `op_timeout(0)` under `sys_run` completes at once, with no wait, though another thread could run: only a positive timeout sleeps
// (kills `src/interp/device.rs:451:53: replace match guard *d > 0 with true in M<'a, 'p, 't>::timer_pending`; decision 6332) On the default path branch 0 runs first and its zero timeout does not hand over, so it takes rank 0 and branch 1 rank 1: `value 1`. Were a zero timeout a sleep, branch 0 would wait while branch 1 can run, branch 1 would take rank 0 and the default path end `value 10`. Branch 1 may also run first, by the preemption at the `par`'s start, as an OS thread may (`value 10` on those paths, decision 6620).
//~ OUTCOME value 1
//~ OUTCOMES value 1 | value 10
effect Nop {
    tail op nop() -> Unit;
}
handler Two[sy: Sys, th: Threads](s: Slots[Unit, once], n: &Atomic[Int], got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sys_run[sy](op_timeout(0));
                let r = fetch_add(self.n, 1, SeqCst);
                let o = fetch_add(self.got, 10 *% r, SeqCst);
                ()
            } else {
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
    with t = Two[sy, th](slots[al](), &n, &got) { t.nop() };
    atomic_load(&got, SeqCst)
}
