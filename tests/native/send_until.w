// A send's deadline on a real device, whose peer reads nothing: once the buffers are full, a send
// ends with ETIMEDOUT, nothing of it sent and no sooner than it was told, by a blocking call and by
// one that only tries (`until` 0). Then every byte that was sent is there to be read.
fn made[p: Panic](r: Result<Fd, Int>) -> Fd { match r { Ok(f) => f, Err(e) => p.panic("a socket was refused") } }
fn now[sy: Sys]() -> Int { sys_run[sy](op_now()) }
fn main[sy: Sys, p: Panic]() -> Int {
    let at: Array[24] u8 = array_repeat(0u8, 24);
    store_le<u8>(array_view_mut(&mut at), 0, 4u8);
    store_le<u32>(array_view_mut(&mut at), 4, 0x0100007fu32);
    let never = 9223372036854775807;
    let l = made[p](sys_run[sy](op_listen(array_view(&at), 4, 0)));
    match sys_run[sy](op_sockname(&l, 0, array_view_mut(&mut at))) { Ok(n) => (), Err(e) => event("sockname") };
    let c = made[p](sys_run[sy](op_connect(array_view(&at), never)));
    let d = made[p](sys_run[sy](op_accept(&l, never)));
    match sys_run[sy](op_set_option(&c, 4, 20000)) { Ok(u) => (), Err(e) => event("option") };
    let b: Array[4096] u8 = array_repeat(1u8, 4096);
    let sent = 0;
    let ends = 0;
    loop {
        if ends == 2 { break } else { () };
        let until = if ends == 0 { now[sy]() +% 30000000 } else { 0 };
        match sys_run[sy](op_send(&c, array_view(&b), until)) {
            Ok(n) => { sent = sent +% wrap<usize, Int>(n) },
            Err(e) => {
                if e == 110 { () } else { event("another error") };
                if now[sy]() < until { event("too soon") } else { () };
                ends = ends +% 1
            }
        }
    };
    if sent > 0 { () } else { event("nothing sent") };
    match sys_run[sy](op_shutdown(&c, 1)) { Ok(u) => (), Err(e) => event("shutdown") };
    let got = 0;
    loop {
        match sys_run[sy](op_recv(&d, array_view_mut(&mut b), never)) {
            Ok(n) => { if n == 0usize { break } else { got = got +% wrap<usize, Int>(n) } },
            Err(e) => { event("recv"); break }
        }
    };
    sys_run[sy](op_close(c));
    sys_run[sy](op_close(d));
    sys_run[sy](op_close(l));
    if got == sent { ends } else { 0 -% 1 }
}
