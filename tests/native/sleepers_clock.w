// Three threads sleep 3, 1 and 2 µs together on the simulated device: they wake in deadline order
// (ranks 2, 0, 1: 201) and the clock ends at the latest deadline, 3 µs, not the 6 µs the delays
// sum to (decision 11795), threaded and serialised alike.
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
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 1000
}
