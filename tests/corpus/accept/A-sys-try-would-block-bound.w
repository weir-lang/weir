// corpus.md §5.R.6 A-sys-try-would-block-bound ✅ R-Sys clause 5 × core.md §4 `would-block`: at most `Rare::WouldBlock` (1) spurious `None` per path, so of two enabled `send`s at most one answers `None`
// The outcome counts the `None` answers: 2 would take a second would-block choice on one path.
//~ OUTCOMES value 0 | value 1
fn main[sy: Sys]() -> Int {
    let out = array_repeat(0u8, 1);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    let a = match sys_try[sy](op_send(&cl, array_view(&out), 9223372036854775807)) { Some(r) => 0, None => 1 };
                    let b = match sys_try[sy](op_send(&cl, array_view(&out), 9223372036854775807)) { Some(r) => 0, None => 1 };
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    a +% b
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
