// corpus.md §5.R.6 A-sys-try-answers ✅ R-Sys clause 5: `sys_try` answers `None` for a `recv` with nothing to read and `Some` once a byte waits; on one path per enabled try the device would block, so the `send` (and the `recv` after it finds nothing) or the `recv` alone answers `None`
// 100: the first `recv` found nothing; +10: the `send` completed; +1: the second `recv` read the byte.
//~ OUTCOMES value 111 | value 110 | value 100
fn main[sy: Sys]() -> Int {
    let out = array_repeat(0u8, 1);
    let inb = array_repeat(0u8, 1);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    let early = match sys_try[sy](op_recv(&sv, array_view_mut(&mut inb), 9223372036854775807)) { Some(r) => 0, None => 100 };
                    let sent = match sys_try[sy](op_send(&cl, array_view(&out), 9223372036854775807)) { Some(r) => 10, None => 0 };
                    let read = match sys_try[sy](op_recv(&sv, array_view_mut(&mut inb), 9223372036854775807)) {
                        Some(r) => match r { Ok(n) => { if n == 1usize { 1 } else { 0 } }, Err(e) => 0 },
                        None => 0
                    };
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    early +% sent +% read
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
