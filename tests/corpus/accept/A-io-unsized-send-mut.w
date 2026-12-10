// corpus.md §5.R.6 A-io-unsized-send-mut ✅ An unsized `&mut Bytes` reborrows as the `&Bytes` operand of `op_send`, at `slot_submit` in a clause and at `sys_run`, as at a call argument (R-Bytes)
// The clause's `b` and `relay`'s `b` are `&mut Bytes`; `op_send` takes `&Bytes`. The run sends through `relay` and reads the byte back.
//~ OUTCOME value 7

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op send(w: Waker, c: &Fd, b: &mut Bytes) -> Result<usize, Int>;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once send(w: Waker, c: &Fd, b: &mut Bytes) cont k { slot_submit[rx](self.s, w, k, op_send(c, b)) }
    finally { slot_drop(self.s) }
}
// --- case ---
fn relay[sy: Sys](c: &Fd, b: &mut Bytes) -> Result<usize, Int> {
    sys_run[sy](op_send(c, b))
}
fn main[sy: Sys, rx: Reactor, al: Alloc]() -> Int {
    with ex = H[rx](slots[al]()) {
        ()
    };
    let out = bytes_new(1);
    let ok = byte_put(&mut out, 0, 7u8);
    let inb = bytes_new(1);
    match sys_run[sy](op_listen(0x7f000001u32, 8080u16, 4)) {
        Ok(l) => match sys_run[sy](op_connect(0x7f000001u32, 8080u16)) {
            Ok(cl) => match sys_run[sy](op_accept(&l)) {
                Ok(sv) => {
                    relay[sy](&cl, &mut out);
                    sys_run[sy](op_recv(&sv, &mut inb));
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    match byte_get(&inb, 0) { Some(x) => { if x == 7u8 { 7 } else { 0 } }, None => 0 }
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
