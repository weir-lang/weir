// corpus.md §5.R.6 A-io-loopback-echo ✅ A client sends one byte over a loopback connection; the server receives it, echoes it back and the client reads the echo
//~ OUTCOME value 7
fn main[sy: Sys]() -> Int {
    let out = array_repeat(0u8, 1);
    let ok = byte_put(array_view_mut(&mut out), 0, 7u8);
    let inb = array_repeat(0u8, 1);
    let echo = array_repeat(0u8, 1);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    sys_run[sy](op_send(&cl, array_view(&out), 9223372036854775807));
                    sys_run[sy](op_recv(&sv, array_view_mut(&mut inb), 9223372036854775807));
                    sys_run[sy](op_send(&sv, array_view(&inb), 9223372036854775807));
                    sys_run[sy](op_recv(&cl, array_view_mut(&mut echo), 9223372036854775807));
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    match byte_get(array_view(&echo), 0) { Some(x) => { if x == 7u8 { 7 } else { 0 } }, None => 0 }
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
