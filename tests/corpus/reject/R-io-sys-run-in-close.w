// corpus.md §5.R.6 R-io-sys-run-in-close ❌ R-Sys: `sys_run_in` takes only an op that waits on a descriptor or the clock; `op_close` consumes its descriptor and is never cancelled, and `op_listen` does not wait, so neither is its operand, and the unchecked run refuses them
//~ UNCHECKED ill-formed

effect Net {
    tail op listen(at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    tail op close(fd: Fd) -> Result<Unit, Int>;
}
handler Blocking[sy: Sys](s: Slots[Unit, once]) for Net shared cross {
    tail listen(at: &Slice u8, backlog: Int) { match sys_run_in[sy](self.s, op_listen(at, backlog, 0)) { Some(r) => r, None => Err<Fd, Int>(125) } }
    tail close(fd: Fd) { match sys_run_in[sy](self.s, op_close(fd)) { Some(r) => r, None => Ok<Unit, Int>(()) } }
    finally { slot_drop(self.s) }
}
//~ ERROR R-Sys @9
//~ ERROR R-Sys @10
fn main[sy: Sys, al: Alloc]() -> Int {
    with ex = Blocking[sy](slots[al]()) {
        match ex.listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4) {
            Ok(l) => { ex.close(l); 1 },
            Err(e) => 0 -% e
        }
    }
}
