// corpus.md §5.R.8 A-io-share-port ✅ `op_listen` with `SHARE_PORT` (1) takes an address that others hold with it, and connections spread over them: of 16 each listener accepts some and together all. One listener that does not share, first or second, keeps the address to itself (`EADDRINUSE`, 98)
// Alike on every device: which listener a connection reaches is the kernel's hash, and on the simulated network the one the fewest reached.
//~ OUTCOME value 0
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn made[sy: Sys](r: Result<Fd, Int>) -> Int { match r { Ok(f) => { sys_run[sy](op_close(f)); 0 }, Err(e) => e } }
fn takes[sy: Sys](l: &Fd) -> Int {
    let n = 0;
    loop {
        match sys_run[sy](op_accept(l, sys_run[sy](op_now()) +% 1000000)) {
            Ok(f) => { sys_run[sy](op_close(f)); n = n +% 1 },
            Err(e) => { check(e, 110, "accept"); break }
        }
    };
    n
}
fn main[sy: Sys]() -> Int {
    let at: Array[8] u8 = array_repeat(0u8, 8);
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 32, 1)) {
        Ok(a) => {
            match sys_run[sy](op_sockname(&a, 0, array_view_mut(&mut at))) { Ok(n) => (), Err(e) => event("sockname") };
            check(made[sy](sys_run[sy](op_listen(array_view(&at), 32, 0))), 98, "one that does not share");
            match sys_run[sy](op_listen(array_view(&at), 32, 1)) {
                Ok(b) => {
                    for i in 0..16 {
                        check(made[sy](sys_run[sy](op_connect(array_view(&at), 9223372036854775807))), 0, "connect")
                    };
                    let m = takes[sy](&a);
                    let n = takes[sy](&b);
                    check(m +% n, 16, "every connection");
                    if m == 0 { event("the first got none") } else { () };
                    if n == 0 { event("the second got none") } else { () };
                    sys_run[sy](op_close(b));
                    ()
                },
                Err(e) => event("a second listener")
            };
            sys_run[sy](op_close(a));
            ()
        },
        Err(e) => event("listen")
    };
    match sys_run[sy](op_listen(b"\x04\x00\x00\x00\x7f\x00\x00\x01", 4, 0)) {
        Ok(a) => {
            match sys_run[sy](op_sockname(&a, 0, array_view_mut(&mut at))) { Ok(n) => (), Err(e) => event("sockname") };
            check(made[sy](sys_run[sy](op_listen(array_view(&at), 4, 1))), 98, "beside one that does not share");
            sys_run[sy](op_close(a));
            ()
        },
        Err(e) => event("listen alone")
    };
    0
}
