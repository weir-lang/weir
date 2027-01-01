// corpus.md §5.K.26 A-io-short-two-recvs ✅ two recvs into 2-byte buffers each report their own count, and the one-short budget lets at most one of them be short: the outcomes are 12, 21 or 22, never 11 (value encoding: first count, then second)
//~ OUTCOMES value 12 | value 21 | value 22
fn main[sy: Sys]() -> Int {
    let out = array_repeat(0u8, 2);
    let in1 = array_repeat(0u8, 2);
    let in2 = array_repeat(0u8, 2);
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    sys_run[sy](op_send(&cl, array_view(&out), 9223372036854775807));
                    sys_run[sy](op_send(&cl, array_view(&out), 9223372036854775807));
                    let r1 = sys_run[sy](op_recv(&sv, array_view_mut(&mut in1), 9223372036854775807));
                    let r2 = sys_run[sy](op_recv(&sv, array_view_mut(&mut in2), 9223372036854775807));
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    match r1 {
                        Ok(n1) => match r2 {
                            Ok(n2) => { if n1 == 2usize { if n2 == 2usize { 22 } else { 21 } } else { if n2 == 2usize { 12 } else { 11 } } },
                            Err(e) => e
                        },
                        Err(e) => e
                    }
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
