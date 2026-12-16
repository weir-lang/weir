// corpus.md §5.R.6 A-io-short-count ✅ A recv into a 2-byte buffer reports the count it delivered: 2 for a full transfer, 1 for a short one
//~ OUTCOMES value 1 | value 2
fn main[sy: Sys]() -> Int {
    let out = array_repeat(0u8, 2);
    let inb = array_repeat(0u8, 2);
    match sys_run[sy](op_listen(0x7f000001u32, 8080u16, 4)) {
        Ok(l) => match sys_run[sy](op_connect(0x7f000001u32, 8080u16)) {
            Ok(cl) => match sys_run[sy](op_accept(&l)) {
                Ok(sv) => {
                    sys_run[sy](op_send(&cl, array_view(&out)));
                    let r = sys_run[sy](op_recv(&sv, array_view_mut(&mut inb)));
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
