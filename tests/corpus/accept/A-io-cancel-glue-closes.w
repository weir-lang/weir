// corpus.md §5.R.6 A-io-cancel-glue-closes ✅ A cancelled `once` op on a completion executor unwinds through a guard that destroys a `Sock`, whose glue closes its `Fd` through the same executor (`linear close`): async drop on the executor's own capability, its other ops staying `once`
// Decision 633: the glue's bound starts at `Dev`'s declared kinds and narrows only the ops it aborts through (none), so `Files`'s `once openat` satisfies it; before, B₀ made every `once` op `linear` and `destroy[ex] s` was R-Bound. The glue's S edge on `ex` is the destroy's own, settled at the task like a callee's (`ex`'s `with` resumes no migrated body), so the spawn's `with` keeps `Files`'s resume envelope. The drain cancels the first `openat` (0), the second (1000: the guard's glue closes `fd`) or neither (1: both closed in the body).
//~ OUTCOMES value 0 | value 1 | value 1000
effect Dev {
    tail op waker() -> Waker;
    once op openat(w: Waker, flags: Int) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Files[rx: Reactor, th: Threads](s: Slots[Unit, once], d: &Fd, p: &Slice u8) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once openat(w: Waker, flags: Int) cont k { slot_submit[rx](self.s, w, k, op_openat(self.d, self.p, flags, 0o644)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    slot_cancel_all[rx](self.s);
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct Sock: destruct { fd: Fd } drop[ex: Dev portable] { ex.close(ex.waker(), self.fd); event("closed") }
fn main[rx: Reactor, th: Threads, al: Alloc, sy: Sys]() -> Int {
    let p: Array[1] u8 = array_repeat(0u8, 1);
    let named = byte_put(array_view_mut(&mut p), 0, 102u8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = {
                let got = atomic(0);
                with ex = Files[rx, th](slots[al](), &d, array_view(&p)) {
                    ex.spawn(|| -> Unit {
                        match ex.openat(ex.waker(), 15) {
                            Ok(fd) => {
                                let s = Sock { fd: fd };
                                let r = ex.openat(ex.waker(), 15) on_abort {
                                    let o = fetch_add(&got, 1000, SeqCst);
                                    destroy[ex] s
                                };
                                match r {
                                    Ok(fd2) => {
                                        ex.close(ex.waker(), fd2);
                                        let o = fetch_add(&got, 1, SeqCst);
                                        ()
                                    },
                                    Err(e) => ()
                                };
                                destroy[ex] s
                            },
                            Err(e) => ()
                        }
                    });
                    ()
                };
                atomic_load(&got, SeqCst)
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
