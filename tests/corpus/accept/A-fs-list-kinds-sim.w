// corpus.md §5.R.8 A-fs-list-kinds-sim ✅ R-Path: `op_list` writes each entry as its kind byte (`st_mode >> 12`: 4 a directory, 8 a file, 10 a link), its name and a NUL, in name order, so a listing tells a directory from a file and a link without opening either; a page from the 2nd entry holds only the link, and a buffer one byte short of an entry is `ERANGE`
// World: the simulated tree, holding the directory `a`, the file `b` and the link `c` → `a`; the listing's 9 bytes are 4 `a` 0 8 `b` 0 10 `c` 0.
//~ OUTCOME value 0
//~ TRACE listed 3, kinds 4 8 10, names a b c, from 2: the link, short: ERANGE
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn check(ok: Bool, what: Str) -> Unit {
    if ok { event(what) } else { event("wrong") }
}
fn both(a: Bool, b: Bool) -> Bool {
    if a { b } else { false }
}
fn at(b: &Slice u8, i: usize) -> Int {
    match byte_get(b, i) { Some(v) => from<u8, Int>(v), None => 0 -% 1 }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let a: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut a), 0, "a");
    let b: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut b), 0, "b");
    let c: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut c), 0, "c");
    let all: Array[9] u8 = array_repeat(0u8, 9);
    let page: Array[3] u8 = array_repeat(0u8, 3);
    let short: Array[2] u8 = array_repeat(0u8, 2);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let m = sys_run[sy](op_mkdirat(&d, array_view(&a), 0o755));
            match sys_run[sy](op_openat(&d, array_view(&b), 6, 0o644)) {
                Ok(fd) => { sys_run[sy](op_close(fd)); () },
                Err(e) => event("wrong")
            };
            let s = sys_run[sy](op_symlinkat(&d, array_view(&a), array_view(&c)));
            check(count(sys_run[sy](op_list(&d, array_view_mut(&mut all), 0usize))) == 3, "listed 3");
            check(both(both(at(array_view(&all), 0usize) == 4, at(array_view(&all), 3usize) == 8), at(array_view(&all), 6usize) == 10), "kinds 4 8 10");
            check(both(both(at(array_view(&all), 1usize) == 97, at(array_view(&all), 4usize) == 98), both(at(array_view(&all), 7usize) == 99, at(array_view(&all), 8usize) == 0)), "names a b c");
            let n = count(sys_run[sy](op_list(&d, array_view_mut(&mut page), 2usize)));
            check(both(n == 1, both(at(array_view(&page), 0usize) == 10, at(array_view(&page), 1usize) == 99)), "from 2: the link");
            check(count(sys_run[sy](op_list(&d, array_view_mut(&mut short), 0usize))) == 0 -% 34, "short: ERANGE");
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
