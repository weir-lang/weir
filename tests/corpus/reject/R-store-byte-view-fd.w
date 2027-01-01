// corpus.md §5.K.184 R-store-byte-view-fd ❌ R-Escape: R-Store clause 4, a callee stores a `&u8` read out of a mapping descriptor's view, and the descriptor is closed before the byte is read
// A descriptor lends its mapping's bytes (`map_bytes`), though its type names none: `h` gained nothing from `&m`. Accepted at 17c1399a7.
//~ ERROR R-Escape @19
//~ ERROR R-Escape @21
//~ UNCHECKED violation raw
struct H: forget { r: &u8 }
fn first(v: &Slice u8) -> &u8 { unsafe { ptr_ref(slice_ptr(v)) } }
fn keep(h: &mut H, m: &Fd) -> Unit { h.r = first(map_bytes(m)); () }
fn main[sy: Sys, p: Panic]() -> Int {
    let f: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut f), 0, "f");
    let z = 7u8;
    let h = H { r: &z };
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            match sys_run[sy](op_openat(&d, array_view(&f), 6, 0o644)) { Ok(w) => { sys_run[sy](op_write_at(&w, array_view(&f), 0usize)); sys_run[sy](op_close(w)); () }, Err(e) => () };
            let r = match sys_run[sy](op_openat(&d, array_view(&f), 65, 0o644)) {
                Ok(m) => {
                    keep(&mut h, &m);
                    sys_run[sy](op_close(m));
                    wrap<u8, Int>(*h.r)
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => e
    }
}
