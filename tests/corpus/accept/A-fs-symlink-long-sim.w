// corpus.md §5.R.8 A-fs-symlink-long-sim ✅ `op_symlinkat` on the simulated tree refuses a target of `PATH_MAX` (4096) bytes or more with `ENAMETOOLONG`, as `symlink(2)` does, so no link is made that `op_readlinkat` could not read back; a target of 4095 bytes is made and read back whole.
// World: the simulated tree, empty; targets of `x` bytes 4095, 4096 and 5000 long.
//~ OUTCOME value 0
//~ TRACE 4095: made, read back 4095, 4096: ENAMETOOLONG, 5000: ENAMETOOLONG, no link left
fn unit(r: Result<Unit, Int>) -> Int {
    match r { Ok(u) => 0, Err(e) => e }
}
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn check(ok: Bool, what: Str) -> Unit {
    if ok { event(what) } else { event("wrong") }
}
fn fill[p: Panic](b: &mut Slice u8, n: usize) -> Unit {
    let k = 0usize;
    loop {
        if k < n { byte_set[p](b, k, 120u8); k = k +% 1usize } else { break }
    }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let short: Array[4095] u8 = array_repeat(0u8, 4095);
    fill[p](array_view_mut(&mut short), 4095usize);
    let max: Array[4096] u8 = array_repeat(0u8, 4096);
    fill[p](array_view_mut(&mut max), 4096usize);
    let over: Array[5000] u8 = array_repeat(0u8, 5000);
    fill[p](array_view_mut(&mut over), 5000usize);
    let a: Array[1] u8 = array_repeat(0u8, 1); put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1); put_str[p](array_view_mut(&mut b), 0, "b");
    let c: Array[1] u8 = array_repeat(0u8, 1); put_str[p](array_view_mut(&mut c), 0, "c");
    let back: Array[4096] u8 = array_repeat(0u8, 4096);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            check(unit(sys_run[sy](op_symlinkat(&d, array_view(&short), array_view(&a)))) == 0, "4095: made");
            check(count(sys_run[sy](op_readlinkat(&d, array_view(&a), array_view_mut(&mut back)))) == 4095, "read back 4095");
            check(unit(sys_run[sy](op_symlinkat(&d, array_view(&max), array_view(&b)))) == 36, "4096: ENAMETOOLONG");
            check(unit(sys_run[sy](op_symlinkat(&d, array_view(&over), array_view(&c)))) == 36, "5000: ENAMETOOLONG");
            let rec: Array[128] u8 = array_repeat(0u8, 128);
            check(count(sys_run[sy](op_statat(&d, array_view(&b), 0, array_view_mut(&mut rec)))) == 0 -% 2, "no link left");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
