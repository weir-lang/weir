// corpus.md §5.R.6 A-io-short-count ✅ A recv into a 2-byte buffer reports the count it delivered: 2 for a full transfer, 1 for a short one
//~ OUTCOMES value 1 | value 2
fn main[sy: Sys]() -> Int {
    let out = array_repeat(0u8, 2);
    let inb = array_repeat(0u8, 2);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    sys_run[sy](op_send(&cl, array_view(&out), 9223372036854775807));
                    let r = sys_run[sy](op_recv(&sv, array_view_mut(&mut inb), 9223372036854775807));
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    match r { Ok(n) => { if n == 2usize { 2 } else { if n == 1usize { 1 } else { 0 } } }, Err(e) => e }
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
