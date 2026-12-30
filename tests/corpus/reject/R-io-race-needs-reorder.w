// corpus.md §5.R.6 R-io-race-needs-reorder ❌ R-Spawn: one worker runs two tasks of a `cross` handler; the device read of `b.b` races with the other task's write in either completion order (decision 1180's witness, decision 2550)
// The first task writes `b.b` after its timeout; the second hands `&b.b` to an `op_write_at` after its own. The worker runs both tasks, but each runs on a strand of its own (decision 2550): the `op_write_at`'s device strand forks from the second task's, which never acquired the first task's write, so the device read races whichever timeout completes first, on the default path too. Before decision 2550 the worker's program order ordered them when completed oldest first, and only a `device` reordering showed the race: that was decision 1180's witness that two completions one worker reaps do not commute for the monitor although their footprints are disjoint. `Cell` is not `copy`, so both tasks hold `b` by reference: a byte array alone each would hold as its own copy (R-Held clause 4, decision 4865). Data-race monitor (the device strand reads the operand's bytes).
//~ ERROR R-Spawn @43
//~ UNCHECKED violation data-race
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    once op put(w: Waker, fd: &Fd, b: &Slice u8) -> Result<usize, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Timers[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    once put(w: Waker, fd: &Fd, b: &Slice u8) cont k { slot_submit[rx](self.s, w, k, op_write_at(fd, b, 0usize)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc, sy: Sys, p: Panic]() -> Int {
    let b = Cell { b: array_repeat(0u8, 1) };
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    with ex = Timers[rx, th](slots[al]()) {
                        ex.spawn(|| -> Unit {
                            ex.nap(ex.waker(), 1);
                            byte_set[p](array_view_mut(&mut b.b), 0, 7u8)
                        });
                        ex.spawn(|| -> Unit {
                            ex.nap(ex.waker(), 1);
                            let r = ex.put(ex.waker(), &fd, array_view(&b.b));
                            ()
                        });
                        ()
                    };
                    sys_run[sy](op_close(fd));
                    0
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
struct Cell: forget { b: Array[1] u8 }
