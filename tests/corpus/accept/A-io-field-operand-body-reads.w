// corpus.md §5.R.6 A-io-field-operand-body-reads ✅ R-io-field-operand-body-write with a body that only reads `buf` while the task's `op_write_at(fd, self.b, …)` is in flight, and writes it once the `with` has drained every op (decision 553)
// Default path: value 16 (the file holds 7, the body read 7, then wrote 9 after the `with`).
//~ OUTCOME value 16
effect Dev {
    once op wr(fd: &Fd) -> Result<usize, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Ex[rx: Reactor, th: Threads](s: Slots[Unit, once], b: &Slice u8) for Dev shared strict cross {
    once wr(fd: &Fd) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_write_at(fd, self.b, 0usize));
        ()
    }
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
                } else { break }
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc, sy: Sys, p: Panic]() -> Int {
    let buf: Array[1] u8 = array_repeat(0u8, 1);
    let ok = byte_put(array_view_mut(&mut buf), 0, 7u8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let seen = 0;
                    with ex = Ex[rx, th](slots[al](), array_view(&buf)) {
                        ex.spawn(|| -> Unit { let r = ex.wr(&fd); () });
                        let r2 = ex.wr(&fd);
                        seen = from<u8, Int>(byte_at[p](array_view(&buf), 0))
                    };
                    let ok2 = byte_put(array_view_mut(&mut buf), 0, 9u8);
                    let dst: Array[1] u8 = array_repeat(0u8, 1);
                    let rr = sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 0usize));
                    sys_run[sy](op_close(fd));
                    from<u8, Int>(byte_at[p](array_view(&dst), 0)) +% from<u8, Int>(byte_at[p](array_view(&buf), 0)) +% seen -% 7
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
