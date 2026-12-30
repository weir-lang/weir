// corpus.md §5.K.194 R-mut-chksimd-device-fd-closed-by-operand ❌ R-Escape: `op_read_at(&fd, &mut dst, …)` under `sys_run` whose offset operand closes `fd`; unchecked, the read uses the moved descriptor (decision 3887)
// Decision 3887's audit: a device op's operands (`sys_run`, `sys_try`, `sys_run_in`, `slot_submit`) were checked one by one; now each is held while the later ones run and checked after, as a call's arguments are.
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
fn main[sy: Sys]() -> Int {
    let dst: Array[1] u8 = array_repeat(0u8, 1);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let name: Array[1] u8 = array_repeat(0u8, 1);
            let named = byte_put(array_view_mut(&mut name), 0, 102u8);
            let r = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let d = match sys_run[sy](op_read_at(&fd, array_view_mut(&mut dst), { sys_run[sy](op_close(fd)); 0usize })) { Ok(n) => 1, Err(e) => 2 };
                    d
                },
                Err(e) => 1000
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
