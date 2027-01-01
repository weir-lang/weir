// corpus.md §5.R.8 A-fs-map-snapshot-sim ✅ R-Path clause 6: a file opened with `MAP` (64) holds a snapshot of its bytes, which `map_bytes` views; a truncation and a rewrite of the file afterwards change nothing the view shows, while a plain read sees them
// The file `f` holds `old\n`; the `MAP` open's view is 4 bytes from `o`. Opening `f` with `WRITE | TRUNC` (10) and writing `X` leaves it 1 byte long, which a `READ` open's read and `op_size` see, and the view still reads `old\n`. `MAP` with `WRITE`, alone or with `DIR` is `EINVAL` (22), and on a directory `EISDIR` (21); `map_bytes` of a descriptor opened without `MAP` is empty.
//~ OUTCOME value 0
//~ TRACE map, rewrite, size 1, read X, view kept, map with write: EINVAL, map without read: EINVAL, map a directory open: EINVAL, map a directory: EISDIR, plain view empty
fn count(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
fn check(got: Int, want: Int, ok: Str) -> Unit {
    if got == want { event(ok) } else { event("wrong") }
}
fn kept[p: Panic](v: &Slice u8) -> Bool {
    if bytes_len(v) == 4usize { if byte_at[p](v, 0usize) == 111u8 { byte_at[p](v, 3usize) == 10u8 } else { false } } else { false }
}
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    let old: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut old), 0, "old\n");
    let x: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut x), 0, "X");
    let back: Array[4] u8 = array_repeat(0u8, 4);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            match sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)) {
                Ok(w) => { sys_run[sy](op_write_at(&w, array_view(&old), 0usize)); sys_run[sy](op_close(w)); () },
                Err(e) => event("wrong")
            };
            match sys_run[sy](op_openat(&d, array_view(&f), 65, 0o644)) {
                Ok(m) => {
                    event("map");
                    let v = map_bytes(&m);
                    match sys_run[sy](op_openat(&d, array_view(&f), 10, 0o644)) {
                        Ok(w) => { sys_run[sy](op_write_at(&w, array_view(&x), 0usize)); sys_run[sy](op_close(w)); event("rewrite") },
                        Err(e) => event("wrong")
                    };
                    match sys_run[sy](op_openat(&d, array_view(&f), 1, 0o644)) {
                        Ok(r) => {
                            check(count(sys_run[sy](op_size(&r))), 1, "size 1");
                            check(count(sys_run[sy](op_read_at(&r, array_view_mut(&mut back), 0usize))), 1, "read X");
                            sys_run[sy](op_close(r));
                            ()
                        },
                        Err(e) => event("wrong")
                    };
                    if kept[p](v) { event("view kept") } else { event("wrong") };
                    sys_run[sy](op_close(m));
                    ()
                },
                Err(e) => event("wrong")
            };
            match sys_run[sy](op_openat(&d, array_view(&f), 66, 0o644)) {
                Ok(m) => { sys_run[sy](op_close(m)); event("wrong") },
                Err(e) => check(e, 22, "map with write: EINVAL")
            };
            match sys_run[sy](op_openat(&d, array_view(&f), 64, 0o644)) {
                Ok(m) => { sys_run[sy](op_close(m)); event("wrong") },
                Err(e) => check(e, 22, "map without read: EINVAL")
            };
            match sys_run[sy](op_openat(&d, array_view(&f), 96, 0o644)) {
                Ok(m) => { sys_run[sy](op_close(m)); event("wrong") },
                Err(e) => check(e, 22, "map a directory open: EINVAL")
            };
            let dot: Array[1] u8 = array_repeat(0u8, 1);
            put_str[p](array_view_mut(&mut dot), 0, ".");
            match sys_run[sy](op_openat(&d, array_view(&dot), 65, 0o644)) {
                Ok(m) => { sys_run[sy](op_close(m)); event("wrong") },
                Err(e) => check(e, 21, "map a directory: EISDIR")
            };
            match sys_run[sy](op_openat(&d, array_view(&f), 1, 0o644)) {
                Ok(r) => {
                    if bytes_len(map_bytes(&r)) == 0usize { event("plain view empty") } else { event("wrong") };
                    sys_run[sy](op_close(r));
                    ()
                },
                Err(e) => event("wrong")
            };
            sys_run[sy](op_close(d));
            0
        },
        Err(e) => e
    }
}
