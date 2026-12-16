// corpus.md §5.R.8 R-fs-path-without-dir ❌ R-Path: `op_openat(&f, 1)` names a file by a path alone, with no directory operand to resolve it beneath; no device op takes a path without one
// R-Path clause 1: authority over files is a directory descriptor the code was handed (R-NoAmbient); the op's type still stands, so its `match` reports nothing more. Static only: the call is ill-formed, and no run reaches a device without it.
//~ ERROR R-Path @7
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    match sys_run[sy](op_openat(&f, 1)) {
        Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
        Err(e) => e
    }
}

//| // surface R-fs-path-without-dir
//| //~ ERROR R-Path @7
//| // `op_openat(&f, 1)` names a file by a path alone, with no directory to resolve it beneath.
//| fn main() -> Int with Sys, Panic {
//|     let f = [0u8; 1];
//|     f.put_str(0, "f");
//|     match sys_run(op_openat(&f, 1)) {
//|         Ok(fd) => {
//|             sys_run(op_close(fd));
//|             0
//|         },
//|         Err(e) => e,
//|     }
//| }
