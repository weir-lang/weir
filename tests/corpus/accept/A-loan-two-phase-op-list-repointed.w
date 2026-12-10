// corpus.md §5.S.2 A-loan-two-phase-op-list-repointed ✅ value 0: R-loan-two-phase-op-list-buffer's neighbour, `w` re-pointed at `c` after the device op, so the loan its write ends is dead (decision 7776)
// Differs from R-loan-two-phase-op-list-buffer in one thing: `w = &c` before the read, so the value does not depend on the directory listed.
//~ OUTCOME value 0
fn main[sy: Sys]() -> u32 {
    let b: Bytes[64] = bytes_new(64);
    let c: Bytes[64] = bytes_new(64);
    let w = &c;
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let r = sys_run[sy](op_list(&d, &mut b, { w = &b; 0usize }));
            let x = sys_run[sy](op_close(d));
            ()
        },
        Err(e) => ()
    };
    w = &c;
    load_le<u32>(w, 0usize)
}
