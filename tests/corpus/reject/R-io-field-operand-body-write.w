// corpus.md §5.R.6 R-io-field-operand-body-write ❌ R-Loan, R-Spawn
// `Ex`'s `wr` clause submits `op_write_at(fd, self.b, 0usize)` with a shared `&Slice u8` field, which the device reads until the op is reaped (R-Device clause 3). The task's op is still in flight when the body, resumed by its own completion, writes `buf` through `byte_put`: on one worker thread the file receives 9 or 0 by completion order. The `with` only checked that `buf` is portable (decision 344); `WithFacts::beside` now makes the body's write R-Spawn (decision 553). Data-race monitor (the device strand reads the operand's bytes).
//~ ERROR R-Loan @41
//~ ERROR R-Spawn @44
//~ UNCHECKED violation data-race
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
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    with ex = Ex[rx, th](slots[al](), array_view(&buf)) {
                        ex.spawn(|| -> Unit { let r = ex.wr(&fd); () });
                        let r2 = ex.wr(&fd);
                        let ok = byte_put(array_view_mut(&mut buf), 0, 9u8);
                        ()
                    };
                    let dst: Array[1] u8 = array_repeat(0u8, 1);
                    let rr = sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), 0usize));
                    sys_run[sy](op_close(fd));
                    from<u8, Int>(byte_at[p](array_view(&dst), 0))
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
//| handler Ex(s: Slots<Unit, once>, b: &[u8]): shared strict cross for Dev with Reactor, th: Threads {
//|     once fn wr(fd: &Fd) cont k { let w = slot_new(self.s); slot_submit(self.s, w, k, op_write_at(fd, self.b, 0)); () }
//|     …
//| }
//| with ex = Ex(slots(), &buf) { ex.spawn(|| { let r = ex.wr(&fd); }); let r2 = ex.wr(&fd); let ok = byte_put(&mut buf, 0, 9); }   // R-Spawn
