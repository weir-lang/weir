// corpus.md §5.R.8 R-fs-path-op-short ❌ R-Path: `op_openat(&d, &f)` gives the directory and the path but leaves out the flags; a path op written with fewer operands than it takes is R-Path whichever it left out, as R-Path clause 1 states since decision 4392 (it read "without its directory operand", which the checker never tested)
// The checker decides on the operand count, never on which operand is missing: the two-operand `op_openat(&f, 1)` of R-fs-path-without-dir and this one are the same shape to it. The op's type still stands, so its `match` reports nothing more. Static only: the call is ill-formed, and no run reaches a device with it.
//~ ERROR R-Path @8
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let f: Array[1] u8 = array_repeat(0u8, 1);
            let r = match sys_run[sy](op_openat(&d, &f)) {
                Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
