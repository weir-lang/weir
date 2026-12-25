// corpus.md §5.K.207 R-device-buffer-of-the-clause ❌ R-Device: a `once` clause submits a write of an array of its own frame, which is gone when the device reads it
// The buffer is written in the operand itself, `array_view(&t)`.
//~ ERROR R-Device @10
//~ UNCHECKED outcome
effect Fs { once op put(c: &Fd) -> Result<usize, Int>; }
handler Fx[rx: Reactor](s: Slots[Unit, once]) for Fs shared strict cross {
    once put(c: &Fd) cont k {
        let w = slot_new(self.s);
        let t = array_repeat(65u8, 1);
        slot_submit[rx](self.s, w, k, op_write_at(c, array_view(&t), 0usize))
    }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) }
            else if slot_inflight(self.s) > 0 { let r = slot_reap[rx](self.s); () }
            else { break }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, sy: Sys, al: Alloc]() -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            with fs = Fx[rx](slots[al]()) { match fs.put(&d) { Ok(n) => (), Err(e) => () } };
            match sys_run[sy](op_close(d)) { Ok(u) => 1, Err(e) => 2 }
        },
        Err(e) => 3
    }
}
