// corpus.md §5.R.8 R-fs-link-ops-path-short ❌ R-Path: `op_readlinkat(&d, &mut b)` leaves out the path and `op_symlinkat(&d, &t)` the link's name; a path op written with fewer operands than it takes is R-Path whichever it left out (R-Path clause 1, whose list holds both link ops)
// Static only: the calls are ill-formed, and no run reaches a device with them.
//~ ERROR R-Path @10
//~ ERROR R-Path @11
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let t: Bytes[1] = bytes_new(1);
            let b: Bytes[8] = bytes_new(8);
            let r = match sys_run[sy](op_readlinkat(&d, &mut b)) { Ok(n) => 0, Err(e) => e };
            let s = match sys_run[sy](op_symlinkat(&d, &t)) { Ok(u) => 0, Err(e) => e };
            sys_run[sy](op_close(d));
            r +% s
        },
        Err(e) => e
    }
}
