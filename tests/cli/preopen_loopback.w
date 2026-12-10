effect Pre {
    once op preopen(name: &Bytes) -> Result<Fd, Int>;
}
handler Lb[lb: Loopback](s: Slots[Unit, once]) for Pre shared cross {
    once preopen(name: &Bytes) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_preopen(name)); () }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[lb](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn opened[sy: Sys](r: Result<Fd, Int>) -> Int {
    match r {
        Ok(fd) => { sys_run[sy](op_close(fd)); 0 },
        Err(e) => e
    }
}
fn check(got: Int, want: Int, ok: Str) -> Unit {
    if got == want { event(ok) } else { event("wrong") }
}
fn main[sy: Sys, lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let name: Bytes[4] = bytes_new(4);
    put_str[p](&mut name, 0, "data");
    check(opened[sy](sys_run[sy](op_preopen(&name))), 0, "sys: opened");
    with ex = Lb[lb](slots[al]()) { check(opened[sy](ex.preopen(&name)), 2, "loopback: ENOENT") };
    check(opened[sy](sys_run[sy](op_cwd())), 0, "cwd");
    0
}
