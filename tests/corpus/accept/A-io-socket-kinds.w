// corpus.md §5.R.8 A-io-socket-kinds ✅ `op_recv_from` of a connection is `EINVAL` (22) and takes nothing: what was sent is there for `op_recv`. `op_send_to` an address of the other family is `EAFNOSUPPORT` (97) however long the datagram, one past what a packet has room for too
// Alike on every device.
//~ OUTCOME value 0
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn made[p: Panic](r: Result<Fd, Int>) -> Fd { match r { Ok(f) => f, Err(e) => p.panic("a socket was refused") } }
fn main[sy: Sys, p: Panic]() -> Int {
    let none = 9223372036854775807;
    let at: Array[24] u8 = array_repeat(0u8, 24);
    store_le<u32>(array_view_mut(&mut at), 0, 4u32);
    store_le<u32>(array_view_mut(&mut at), 4, 0x0100007fu32);
    let u = made[p](sys_run[sy](op_bind(array_view(&at), 0)));
    let l = made[p](sys_run[sy](op_listen(array_view(&at), 4, 0)));
    check(count(sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut at)))), 8, "sockname");
    let c = made[p](sys_run[sy](op_connect(array_view(&at), none)));
    let d = made[p](sys_run[sy](op_accept(&l, none)));
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let from: Array[24] u8 = array_repeat(0u8, 24);
    check(count(sys_run[sy](op_send(&c, b"abcdef", none))), 6, "send");
    check(count(sys_run[sy](op_recv_from(&d, slice_mut(array_view_mut(&mut b), 0, 3), array_view_mut(&mut from), none))), 0 -% 22, "a sender of a connection's");
    check(count(sys_run[sy](op_recv(&d, array_view_mut(&mut b), none))), 6, "what was sent");
    check(count(sys_run[sy](op_recv_from(&l, array_view_mut(&mut b), array_view_mut(&mut from), none))), 0 -% 22, "a sender of a listener's");
    let long: Array[65536] u8 = array_repeat(1u8, 65536);
    let six = b"\x06\x00\x09\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00";
    check(count(sys_run[sy](op_send_to(&u, array_view(&long), six, none))), 0 -% 97, "a long one to the other family");
    check(count(sys_run[sy](op_send_to(&u, b"x", six, none))), 0 -% 97, "a short one to the other family");
    sys_run[sy](op_close(d));
    sys_run[sy](op_close(c));
    sys_run[sy](op_close(l));
    sys_run[sy](op_close(u));
    0
}
