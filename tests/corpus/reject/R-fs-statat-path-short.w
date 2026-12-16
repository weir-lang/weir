// corpus.md §5.R.8 R-fs-statat-path-short ❌ R-Path: `op_statat(&d, &f, &mut rec)` gives the directory, the path and the buffer but leaves out `follow`; a path op written with fewer operands than it takes is R-Path whichever it left out (R-Path clause 1, whose list holds `op_statat`)
// Static only: the call is ill-formed, and no run reaches a device with it.
//~ ERROR R-Path @9
fn main[sy: Sys]() -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let f: Array[1] u8 = array_repeat(0u8, 1);
            let rec: Array[128] u8 = array_repeat(0u8, 128);
            let r = match sys_run[sy](op_statat(&d, &f, &mut rec)) {
                Ok(n) => 0,
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
