// corpus.md §5.R.6 A-io-unsized-send-mut ✅ An unsized `&mut Slice u8` reborrows as the `&Slice u8` operand of `op_send`, at `slot_submit` in a clause and at `sys_run`, as at a call argument (R-Bytes)
// The clause's `b` and `relay`'s `b` are `&mut Slice u8`; `op_send` takes `&Slice u8`. The run sends through `relay` and reads the byte back.
//~ OUTCOME value 7

// --- shared setup ---
effect Net3 {
    tail op waker() -> Waker;
    once op send(w: Waker, c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    tail waker() { slot_new(self.s) }
    once send(w: Waker, c: &Fd, b: &mut Slice u8) cont k { slot_submit[rx](self.s, w, k, op_send(c, &*b, 9223372036854775807)) }
    finally { slot_drop(self.s) }
}
// --- case ---
fn relay[sy: Sys](c: &Fd, b: &mut Slice u8) -> Result<usize, Int> {
    sys_run[sy](op_send(c, &*b, 9223372036854775807))
}
fn main[sy: Sys, rx: Reactor, al: Alloc]() -> Int {
    with ex = H[rx](slots[al]()) {
        ()
    };
    let out = array_repeat(0u8, 1);
    let ok = byte_put(array_view_mut(&mut out), 0, 7u8);
    let inb = array_repeat(0u8, 1);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    relay[sy](&cl, array_view_mut(&mut out));
                    sys_run[sy](op_recv(&sv, array_view_mut(&mut inb), 9223372036854775807));
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    match byte_get(array_view(&inb), 0) { Some(x) => { if x == 7u8 { 7 } else { 0 } }, None => 0 }
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
