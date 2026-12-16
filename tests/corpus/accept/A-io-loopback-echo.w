// corpus.md §5.R.6 A-io-loopback-echo ✅ A client sends one byte over a loopback connection; the server receives it, echoes it back and the client reads the echo
//~ OUTCOME value 7
fn main[sy: Sys]() -> Int {
    let out = array_repeat(0u8, 1);
    let ok = byte_put(array_view_mut(&mut out), 0, 7u8);
    let inb = array_repeat(0u8, 1);
    let echo = array_repeat(0u8, 1);
    match sys_run[sy](op_listen(0x7f000001u32, 8080u16, 4)) {
        Ok(l) => match sys_run[sy](op_connect(0x7f000001u32, 8080u16)) {
            Ok(cl) => match sys_run[sy](op_accept(&l)) {
                Ok(sv) => {
                    sys_run[sy](op_send(&cl, array_view(&out)));
                    sys_run[sy](op_recv(&sv, array_view_mut(&mut inb)));
                    sys_run[sy](op_send(&sv, array_view(&inb)));
                    sys_run[sy](op_recv(&cl, array_view_mut(&mut echo)));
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
