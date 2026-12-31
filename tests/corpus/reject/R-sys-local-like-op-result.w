// corpus.md §5.K.26 R-sys-local-like-op-result ❌ R-Linear: a local named like a device op hides it from no call (decision 3913), so `sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0))` runs the device op, and its `Result<Fd, Int>` holds a descriptor nothing closes (R-Sys before, when the local shadowed the op in the checker alone)

//~ ERROR R-Linear @6
fn main[sy: Sys]() -> Int {
    let op_listen = |p: Int, q: Int| -> Int { p +% q };
    sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0));
    0
}
