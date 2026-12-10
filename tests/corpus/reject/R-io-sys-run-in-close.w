// corpus.md §5.R.6 R-io-sys-run-in-close ❌ R-Sys: `sys_run_in` takes only an op that waits on a descriptor or the clock; `op_close` consumes its descriptor and is never cancelled, and `op_listen` does not wait, so neither is its operand, and the unchecked run refuses them
//~ UNCHECKED ill-formed

effect Net {
    tail op listen(port: u16, backlog: Int) -> Result<Fd, Int>;
    tail op close(fd: Fd) -> Result<Unit, Int>;
}
handler Blocking[sy: Sys](s: Slots[Unit, once]) for Net shared cross {
    tail listen(port: u16, backlog: Int) { match sys_run_in[sy](self.s, op_listen(0x7f000001u32, port, backlog)) { Some(r) => r, None => Err<Fd, Int>(125) } }
    tail close(fd: Fd) { match sys_run_in[sy](self.s, op_close(fd)) { Some(r) => r, None => Ok<Unit, Int>(()) } }
    finally { slot_drop(self.s) }
}
//~ ERROR R-Sys @9
//~ ERROR R-Sys @10
fn main[sy: Sys, al: Alloc]() -> Int {
    with ex = Blocking[sy](slots[al]()) {
        match ex.listen(8080, 4) {
            Ok(l) => { ex.close(l); 1 },
            Err(e) => 0 -% e
        }
    }
}
