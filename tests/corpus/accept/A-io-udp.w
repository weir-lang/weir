// corpus.md §5.R.8 A-io-udp ✅ `op_bind` opens a socket of datagrams, `op_send_to` sends one and `op_recv_from` receives the oldest with its sender's record: each comes whole, an empty one too, and one longer than the room for it answers its own length, its rest lost. A wait with none there times out (110), `sys_try` answers `None`, a datagram to nobody is sent all the same, one past 65507 bytes is `EMSGSIZE` (90), one to the other family `EAFNOSUPPORT` (97), and a sender's room under 24 bytes `ERANGE` (34)
// Alike on every device: the ports are ones it picks.
//~ OUTCOME value 0
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn number(r: Result<Int, Int>) -> Int { match r { Ok(n) => n, Err(e) => 0 -% e } }
fn done(r: Result<Unit, Int>) -> Int { match r { Ok(u) => 0, Err(e) => e } }
fn made[sy: Sys](r: Result<Fd, Int>) -> Int { match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e } }
fn soon[sy: Sys]() -> Int { sys_run[sy](op_now()) +% 2000000 }
fn at[sy: Sys](s: &Fd) -> Array[24] u8 {
    let b: Array[24] u8 = array_repeat(0u8, 24);
    match sys_run[sy](op_sockname(s, 0, array_view_mut(&mut b))) { Ok(n) => (), Err(e) => event("sockname") };
    b
}
fn send[sy: Sys](s: &Fd, b: &Slice u8, to: &Array[24] u8) -> Int { count(sys_run[sy](op_send_to(s, b, array_view(to), 9223372036854775807))) }
// Receives from `s` within 60 s into 4 bytes: the length it answers, its first byte checked, and its sender.
fn recv[sy: Sys](s: &Fd, first: u8, by: &Array[24] u8, what: Str) -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let from: Array[24] u8 = array_repeat(0u8, 24);
    let n = count(sys_run[sy](op_recv_from(s, array_view_mut(&mut b), array_view_mut(&mut from), sys_run[sy](op_now()) +% 60000000000)));
    if load_le<u8>(array_view(&b), 0) == first { () } else { event(what) };
    if load_le<u64>(array_view(&from), 0) == load_le<u64>(array_view(by), 0) { () } else { event("another sender") };
    n
}
fn talk[sy: Sys](a: &Fd, b: &Fd) -> Unit {
    let none = 9223372036854775807;
    let ours = at[sy](a);
    let theirs = at[sy](b);
    let room: Array[8] u8 = array_repeat(0u8, 8);
    let from: Array[24] u8 = array_repeat(0u8, 24);
    let short: Array[23] u8 = array_repeat(0u8, 23);
    let t = soon[sy]();
    check(count(sys_run[sy](op_recv_from(b, array_view_mut(&mut room), array_view_mut(&mut from), t))), 0 -% 110, "a receive of nothing");
    if sys_run[sy](op_now()) >= t { () } else { event("before its deadline") };
    match sys_try[sy](op_recv_from(b, array_view_mut(&mut room), array_view_mut(&mut from), none)) { Some(r) => event("a try of nothing"), None => () };
    check(number(sys_run[sy](op_poll(b, 5, none))), 4, "a poll of nothing");
    check(send[sy](a, b"hello", &theirs), 5, "send");
    check(send[sy](a, b"", &theirs), 0, "send none");
    check(send[sy](a, b"again and again", &theirs), 15, "send more");
    check(send[sy](a, b"bye", &theirs), 3, "send last");
    check(number(sys_run[sy](op_poll(b, 5, none))), 5, "a poll of four");
    check(recv[sy](b, 104u8, &ours, "the first"), 5, "the first's length");
    check(recv[sy](b, 0u8, &ours, "the empty one"), 0, "the empty one's length");
    check(recv[sy](b, 97u8, &ours, "the long one"), 15, "the long one's length");
    check(count(sys_run[sy](op_recv_from(b, array_view_mut(&mut room), array_view_mut(&mut short), none))), 0 -% 34, "a short room");
    check(recv[sy](b, 98u8, &ours, "the last"), 3, "the last's length");
    match sys_try[sy](op_send_to(b, b"back", array_view(&ours), none)) { Some(r) => check(count(r), 4, "a try to send"), None => event("a full buffer") };
    check(recv[sy](a, 98u8, &theirs, "the answer"), 4, "the answer's length");
    let long: Array[65508] u8 = array_repeat(1u8, 65508);
    check(count(sys_run[sy](op_send_to(a, array_view(&long), array_view(&theirs), none))), 0 -% 90, "one too long");
    check(count(sys_run[sy](op_send_to(a, b"x", b"\x06\x00\x09\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00", none))), 0 -% 97, "the other family");
    check(count(sys_run[sy](op_send_to(a, b"x", b"\x04\x00\x00\x00\x7f\x00\x00\x01", none))), 0 -% 22, "to port 0");
    check(count(sys_run[sy](op_send_to(a, b"x", b"\x04\x00\x09\x00\xff\xff\xff\xff", none))), 0 -% 13, "a broadcast");
    check(done(sys_run[sy](op_set_option(a, 5, 1))), 0, "broadcast");
    check(number(sys_run[sy](op_get_option(a, 5))), 1, "broadcast, set");
    check(done(sys_run[sy](op_set_option(a, 4, 9000))), 0, "send buffer");
    check(number(sys_run[sy](op_get_option(a, 4))), 9000, "send buffer, set");
    check(done(sys_run[sy](op_set_option(a, 1, 1))), 95, "no delay");
    check(number(sys_run[sy](op_get_option(a, 2))), 0 -% 95, "keep-alive");
    check(done(sys_run[sy](op_shutdown(a, 0))), 107, "shutdown");
    check(count(sys_run[sy](op_sockname(a, 1, array_view_mut(&mut from)))), 0 -% 107, "its peer");
    check(send[sy](b, b"still", &ours), 5, "send after a shutdown");
    check(recv[sy](a, 115u8, &theirs, "after a shutdown"), 5, "its length after a shutdown")
}
fn main[sy: Sys]() -> Int {
    let none = 9223372036854775807;
    match sys_run[sy](op_bind(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 0)) {
        Ok(a) => {
            match sys_run[sy](op_bind(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 0)) {
                Ok(b) => {
                    talk[sy](&a, &b);
                    let gone = at[sy](&b);
                    check(made[sy](sys_run[sy](op_bind(array_view(&gone), 0))), 98, "a taken address");
                    check(made[sy](sys_run[sy](op_bind(array_view(&gone), 1))), 98, "one that does not share");
                    sys_run[sy](op_close(b));
                    check(send[sy](&a, b"nobody", &gone), 6, "to nobody");
                    check(made[sy](sys_run[sy](op_bind(array_view(&gone), 0))), 0, "an address given up")
                },
                Err(e) => event("a second bind")
            };
            // One on every address sends from the host's own.
            match sys_run[sy](op_bind(b"\x04\x00\x00\x00\x00\x00\x00\x00", 1)) {
                Ok(c) => {
                    let to = at[sy](&c);
                    check(made[sy](sys_run[sy](op_bind(array_view(&to), 1))), 0, "a shared address");
                    check(send[sy](&a, b"any", &to), 3, "to every address");
                    let own = at[sy](&a);
                    check(recv[sy](&c, 97u8, &own, "on every address"), 3, "its length");
                    store_le<u32>(array_view_mut(&mut to), 4, 0x0100007fu32);
                    check(send[sy](&c, b"own", &own), 3, "from every address");
                    check(recv[sy](&a, 111u8, &to, "from the host's own"), 3, "its length");
                    sys_run[sy](op_close(c));
                    ()
                },
                Err(e) => event("bind to every address")
            };
            sys_run[sy](op_close(a));
            ()
        },
        Err(e) => event("bind")
    };
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let b: Array[24] u8 = array_repeat(0u8, 24);
            let one: Array[1] u8 = array_repeat(0u8, 1);
            check(count(sys_run[sy](op_send_to(&d, b"x", b"\x04\x00\x09\x00\x7f\x00\x00\x01", none))), 0 -% 88, "a directory");
            check(count(sys_run[sy](op_recv_from(&d, array_view_mut(&mut one), array_view_mut(&mut b), none))), 0 -% 88, "of a directory");
            sys_run[sy](op_close(d));
            ()
        },
        Err(e) => event("cwd")
    };
    check(made[sy](sys_run[sy](op_bind(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 2))), 22, "flags");
    check(made[sy](sys_run[sy](op_bind(b"\x05\x00\x00\x00\x7f\x00\x00\x01", 0))), 22, "a family of none");
    0
}
