// corpus.md §5.R.6 A-io-sys-run-in-cancel-blocked ✅ R-Sys clause 7, R-Par clause 11: a task waits in `sys_run_in` on an `accept` no one reaches while a sibling task's `stop` clause calls `slot_cancel_all`: the wait answers `None`, whether the request came while it waited (a path where the waiter runs first) or before it began (the sticky request), so every path ends `value 1`

// --- shared setup ---
effect Net {
    tail op listen(at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    tail op connect(at: &Slice u8) -> Result<Fd, Int>;
    tail op accept(l: &Fd) -> Result<Fd, Int>;
    tail op close(fd: Fd) -> Result<Unit, Int>;
    tail op stop() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
// A blocking executor: `accept` and `connect` wait in the table (`sys_run_in`), and `stop` asks
// every such wait to cancel, answering `Err(125)`.
handler Blocking[sy: Sys, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail listen(at: &Slice u8, backlog: Int) { sys_run[sy](op_listen(at, backlog, 0)) }
    tail connect(at: &Slice u8) { match sys_run_in[sy](self.s, op_connect(at, 9223372036854775807)) { Some(r) => r, None => Err<Fd, Int>(125) } }
    tail accept(l: &Fd) { match sys_run_in[sy](self.s, op_accept(l, 9223372036854775807)) { Some(r) => r, None => Err<Fd, Int>(125) } }
    tail close(fd: Fd) { sys_run[sy](op_close(fd)) }
    tail stop() { slot_cancel_all[sy](self.s) }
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
// The stopper is spawned first, so on the default path (and on one thread) its request comes
// before the `accept`; the paths that run the waiter first block it until the request wakes it.
//~ OUTCOME value 1
//~ EVERY value 1
//~ TRACE stop
fn main[sy: Sys, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            with ex = Blocking[sy, th](slots[al]()) {
                ex.spawn(|| -> Unit { ex.stop(); event("stop") });
                ex.spawn(|| -> Unit {
                    match ex.accept(&l) {
                        Ok(c) => { ex.close(c); () },
                        Err(e) => { if e == 125 { let o = fetch_add(&got, 1, SeqCst); () } else { () } }
                    }
                })
            };
            sys_run[sy](op_close(l));
            atomic_load(&got, SeqCst)
        },
        Err(e) => 0 -% e
    }
}
