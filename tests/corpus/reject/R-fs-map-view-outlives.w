// corpus.md §5.R.8 R-fs-map-view-outlives ❌ R-Escape: the view `map_bytes(&m)` borrows the mapping descriptor `m`, so a read of the view after `m` is closed depends on a destroyed value
// The snapshot a `MAP` open holds lives as long as its descriptor (R-Path clause 6): closing `m` while `v` lives would leave `v` reading storage the close freed, which the interpreter, run without the checker, reports as a stale borrow.
//~ ERROR R-Escape @15
//~ UNCHECKED violation borrow-liveness
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            match sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)) { Ok(w) => { sys_run[sy](op_write_at(&w, array_view(&f), 0usize)); sys_run[sy](op_close(w)); () }, Err(e) => () };
            let r = match sys_run[sy](op_openat(&d, array_view(&f), 65, 0o644)) {
                Ok(m) => {
                    let v = map_bytes(&m);
                    sys_run[sy](op_close(m));
                    wrap<u8, Int>(byte_at[p](v, 0usize))
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
