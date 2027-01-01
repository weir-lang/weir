// corpus.md §5.K.42 A-memory-reclaimed-near-limit ✅ with less than 1 MiB below the memory limit, storage that ends returns its count: a released arena's objects, a removed and closed file's bytes, a freed raw allocation, a closed connection's unread bytes and received bytes
// (kills `src/interp/region.rs:232:36: replace == with != in M<'a, 'p, 't>::finish_release`, `src/interp/device.rs:405:42: replace -= with += in M<'a, 'p, 't>::close_fd`, `src/interp/raw.rs:141:18: replace -= with += in M<'a, 'p, 't>::free_raw`, `src/interp/device.rs:395:26: replace -= with += in M<'a, 'p, 't>::close_fd`, `src/interp/device.rs:422:18: replace -= with += in M<'a, 'p, 't>::recv`) Decision 569: 253½ MiB stay live in `a`, with a 1 MiB buffer beside them, so each step below (1 MiB held, then returned) peaks under the 2^28-byte limit by about 0.5 MiB. A mutant that keeps or adds the count where storage ends leaves 1 MiB more live, and the next step exhausts the memory limit. Value 1 + 1 + 1.
//~ OUTCOME value 3
struct Big: forget { b: Array[1048576] u8 }
struct Half: forget { b: Array[524288] u8 }
fn conn[sy: Sys](buf: &mut Array[1048576] u8, take: Bool) -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => match sys_run[sy](op_connect(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 9223372036854775807)) {
            Ok(cl) => match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                Ok(sv) => {
                    let s = sys_run[sy](op_send(&cl, array_view(&*buf), 9223372036854775807));
                    if take { let r = sys_run[sy](op_recv(&sv, array_view_mut(buf), 9223372036854775807)); () } else { () };
                    sys_run[sy](op_close(sv));
                    sys_run[sy](op_close(cl));
                    sys_run[sy](op_close(l));
                    1
                },
                Err(e) => { sys_run[sy](op_close(cl)); sys_run[sy](op_close(l)); e }
            },
            Err(e) => { sys_run[sy](op_close(l)); e }
        },
        Err(e) => e
    }
}
fn main[al: Alloc, fr: Free, sy: Sys]() -> Int {
    let a = arena[al]();
    let i = 0;
    loop {
        if i == 253 { break } else { () };
        let r = alloc_ref(a, Big { b: array_repeat(0u8, 1048576) });
        i = i +% 1;
    };
    let h = alloc_ref(a, Half { b: array_repeat(0u8, 524288) });
    let buf: Array[1048576] u8 = array_repeat(0u8, 1048576);
    {
        let a2 = arena[al]();
        let r = alloc_ref(a2, Big { b: array_repeat(0u8, 1048576) });
    };
    let one: Array[1] u8 = array_repeat(0u8, 1);
    let name: Array[1] u8 = array_repeat(0u8, 1);
    let named = byte_put(array_view_mut(&mut name), 0, 102u8);
    let w = match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let w = match sys_run[sy](op_openat(&d, array_view(&name), 15, 0o644)) {
                Ok(fd) => {
                    let r = sys_run[sy](op_write_at(&fd, array_view(&one), 1048575usize));
                    let x = sys_run[sy](op_removeat(&d, array_view(&name)));
                    sys_run[sy](op_close(fd));
                    1
                },
                Err(e) => e
            };
            sys_run[sy](op_close(d));
            w
        },
        Err(e) => e
    };
    let q = alloc_raw<Int>[al](131072usize);
    unsafe { free_raw[fr](q, 131072usize) };
    let c1 = conn[sy](&mut buf, false);
    let c2 = conn[sy](&mut buf, true);
    w +% c1 +% c2
}
