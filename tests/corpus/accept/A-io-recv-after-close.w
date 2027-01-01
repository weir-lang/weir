// corpus.md §5.R.6 A-io-recv-after-close ✅ A recv on a connection whose peer has closed with nothing queued returns Ok(0)
//~ OUTCOME value 0
fn main[sy: Sys]() -> Int {
    let buf = array_repeat(0u8, 4);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    sys_run[sy](op_close(cl));
                    let r = sys_run[sy](op_recv(&sv, array_view_mut(&mut buf), 9223372036854775807));
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(l));
                    match r { Ok(n) => { if n == 0usize { 0 } else { 1 } }, Err(e) => e }
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
