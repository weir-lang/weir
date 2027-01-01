// corpus.md §5.R.6 A-io-sys-run-in-completion-first ✅ R-Sys clause 7, R-Device clause 7: an `accept` waiting in `sys_run_in` that a sibling's `connect` enables and its `stop` then asks to cancel is woken by both, and the device chooses (`device-cancel`), as for an entry in flight: the completion (natively it always wins) accepts the connection, `value 1`; the request answers `None`, `value 10`, as does an `accept` made after the request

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
// 1: the `accept` completed; 10: it answered `None`, the connection left waiting.
//~ OUTCOME value 10
//~ OUTCOMES value 1 | value 10
fn main[sy: Sys, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            with ex = Blocking[sy, th](slots[al]()) {
                ex.spawn(|| -> Unit {
                    match ex.connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01") {
                        Ok(c) => {
                            ex.stop();
                            ex.close(c); ()
                        },
                        Err(e) => ()
                    }
                });
                ex.spawn(|| -> Unit {
                    match ex.accept(&l) {
                        Ok(c) => { let o = fetch_add(&got, 1, SeqCst); ex.close(c); () },
                        Err(e) => { if e == 125 { let o = fetch_add(&got, 10, SeqCst); () } else { () } }
                    }
                })
            };
            sys_run[sy](op_close(l));
            atomic_load(&got, SeqCst)
        },
        Err(e) => 0 -% e
    }
}
