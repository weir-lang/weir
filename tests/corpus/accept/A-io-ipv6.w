// corpus.md §5.R.8 A-io-ipv6 ✅ An address record of family 6 (24 bytes: its port, its 16 octets, its scope) goes wherever one does: a listener on `::1` is reached there and at `::`, each end's `op_sockname` is a record of 24 bytes, one it does not fit in `ERANGE` (34). The families are apart: a connect to the port at `127.0.0.1` is refused (111), and `::` and `0.0.0.0` listen on one port side by side. A record cut short is `EINVAL` (22)
// Alike on every device that has `::1`: the ports are ones the device picks.
//~ OUTCOME value 0
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn made[sy: Sys](r: Result<Fd, Int>) -> Int { match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e } }
fn port(b: &Slice u8) -> Int { if b.len >= 4 { wrap<u16, Int>(load_le<u16>(b, 2)) } else { 0 } }
// Whether `b` is the record of `::1`.
fn is_ours(b: &Slice u8) -> Bool {
    if b.len >= 24 {
        if load_le<u16>(b, 0) == 6u16 { if load_le<u64>(b, 4) == 0u64 { if load_le<u64>(b, 12) == 0x0100000000000000u64 { load_le<u32>(b, 20) == 0u32 } else { false } } else { false } } else { false }
    } else {
        false
    }
}
fn at(b: &mut Array[24] u8, port: Int) -> Unit { store_le<u16>(array_view_mut(&mut *b), 2, wrap<Int, u16>(port)) }
fn named[sy: Sys](s: &Fd, peer: Int, what: Str) -> Int {
    let b: Array[32] u8 = array_repeat(7u8, 32);
    let short: Array[23] u8 = array_repeat(0u8, 23);
    check(count(sys_run[sy](op_sockname(s, peer, array_view_mut(&mut b)))), 24, what);
    if is_ours(array_view(&b)) { () } else { event(what) };
    check(count(sys_run[sy](op_sockname(s, peer, array_view_mut(&mut short)))), 0 -% 34, "a short room");
    port(array_view(&b))
}
fn talk[sy: Sys](l: &Fd, to: &Slice u8, p: Int) -> Unit {
    let none = 9223372036854775807;
    match sys_run[sy](op_connect(to, none)) {
        Ok(c) => {
            match sys_run[sy](op_accept(l, none)) {
                Ok(s) => {
                    check(named[sy](&s, 0, "the server's end"), p, "its port");
                    check(named[sy](&c, 1, "the client's peer"), p, "its port");
                    check(named[sy](&s, 1, "the server's peer"), named[sy](&c, 0, "the client's end"), "their port");
                    let b: Array[4] u8 = array_repeat(0u8, 4);
                    check(count(sys_run[sy](op_send(&c, b"six", none))), 3, "send");
                    check(count(sys_run[sy](op_recv(&s, array_view_mut(&mut b), none))), 3, "recv");
                    sys_run[sy](op_close(s));
                    ()
                },
                Err(e) => event("accept")
            };
            sys_run[sy](op_close(c));
            ()
        },
        Err(e) => event("connect")
    }
}
fn main[sy: Sys]() -> Int {
    let none = 9223372036854775807;
    let own: Array[24] u8 = array_repeat(0u8, 24);
    store_le<u8>(array_view_mut(&mut own), 0, 6u8);
    let any = own;
    store_le<u8>(array_view_mut(&mut own), 19, 1u8);
    match sys_run[sy](op_listen(array_view(&own), 4, 0)) {
        Ok(l) => {
            let p = named[sy](&l, 0, "the listener");
            at(&mut own, p);
            at(&mut any, p);
            talk[sy](&l, array_view(&own), p);
            talk[sy](&l, array_view(&any), p);
            let four: Array[24] u8 = array_repeat(0u8, 24);
            store_le<u8>(array_view_mut(&mut four), 0, 4u8);
            store_le<u32>(array_view_mut(&mut four), 4, 0x0100007fu32);
            at(&mut four, p);
            check(made[sy](sys_run[sy](op_connect(array_view(&four), none))), 111, "a connect of the other family");
            check(made[sy](sys_run[sy](op_listen(array_view(&any), 4, 0))), 98, "a listener on every address");
            sys_run[sy](op_close(l));
            ()
        },
        Err(e) => event("listen")
    };
    match sys_run[sy](op_listen(array_view(&any), 4, 0)) {
        Ok(l) => {
            let four: Array[24] u8 = array_repeat(0u8, 24);
            store_le<u8>(array_view_mut(&mut four), 0, 4u8);
            at(&mut four, port(array_view(&any)));
            check(made[sy](sys_run[sy](op_listen(array_view(&four), 4, 0))), 0, "both families");
            talk[sy](&l, array_view(&own), port(array_view(&any)));
            sys_run[sy](op_close(l));
            ()
        },
        Err(e) => event("listen on every address")
    };
    check(made[sy](sys_run[sy](op_listen(b"\x06\x00\x90\x1f\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\xff\xff\x7f\x00\x00\x01\x00\x00\x00\x00", 4, 0))), 22, "a listener on an IPv4 address as IPv6 writes it");
    check(made[sy](sys_run[sy](op_bind(b"\x06\x00\x90\x1f\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\xff\xff\x7f\x00\x00\x01\x00\x00\x00\x00", 0))), 22, "datagrams there");
    check(made[sy](sys_run[sy](op_connect(b"\x06\x00\x90\x1f\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00", none))), 22, "cut short");
    0
}
