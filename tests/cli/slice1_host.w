// Device slice 1 against the host (systems.md §27.3-§27.5): the wall clock, a link made and read
// back, a file's record through the link, and a listing's kinds, beneath the working directory,
// which holds the 5-byte file `f`. Under `weir run` the host's device answers (its clock, its
// files, written through); under `weir explore` the simulated clock and the overlay, whose loaded
// file keeps the host's record. The value counts the checks that failed. Offsets: mask 0, mode 4,
// size 32, modification seconds 80, birth seconds 112.
fn check(ok: Bool, what: Str) -> Int {
    if ok { event(what); 0 } else { event("wrong"); 1 }
}
fn both(a: Bool, b: Bool) -> Bool {
    if a { b } else { false }
}
fn u32_at[p: Panic](b: &Bytes, at: usize) -> Int {
    from<u32, Int>(load_le<u32>[p](b, at))
}
fn u64_at[p: Panic](b: &Bytes, at: usize) -> Int {
    wrap<u64, Int>(load_le<u64>[p](b, at))
}
fn at(b: &Bytes, i: usize) -> Int {
    match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 -% 1 }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let w = sys_run[sy](op_realtime());
    let clock = if w > 1577836800000000000 {
        check(true, "the host's clock")
    } else {
        check(w == 1000000000000000000, "the simulated clock")
    };
    let f: Bytes[1] = bytes_new(1);
    put_str[p](&mut f, 0, "f");
    let l: Bytes[1] = bytes_new(1);
    put_str[p](&mut l, 0, "l");
    let two: Bytes[2] = bytes_new(2);
    let rec: Bytes[128] = bytes_new(128);
    let names: Bytes[8] = bytes_new(8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let made = match sys_run[sy](op_symlinkat(&d, &f, &l)) { Ok(u) => 0, Err(e) => e };
            let n = match sys_run[sy](op_readlinkat(&d, &l, &mut two)) { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e };
            let a = check(both(made == 0, both(n == 1, at(&two, 0usize) == 102)), "linked and read back");
            let r = match sys_run[sy](op_statat(&d, &l, 1, &mut rec)) { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e };
            let mode = u32_at[p](&rec, 4usize);
            let b = check(both(r == 128, both(both(mode >= 32768, mode < 36864), u64_at[p](&rec, 32usize) == 5)), "through it: a file of 5 bytes");
            let born = if u32_at[p](&rec, 0usize) == 4095 { u64_at[p](&rec, 112usize) > 1577836800 } else { true };
            let c = check(both(u64_at[p](&rec, 80usize) > 1577836800, born), "its times the host's");
            let k = match sys_run[sy](op_list(&d, &mut names, 0usize)) { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e };
            let e = check(both(k == 2, both(at(&names, 0usize) == 8, at(&names, 3usize) == 10)), "listed: a file and a link");
            let gone = sys_run[sy](op_removeat(&d, &l));
            sys_run[sy](op_close(d));
            clock +% a +% b +% c +% e
        },
        Err(e) => e
    }
}
