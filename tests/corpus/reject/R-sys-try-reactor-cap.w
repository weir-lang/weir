// corpus.md §5.R.6 R-sys-try-reactor-cap ❌ R-Sys: an executor with only the root's `Reactor` cannot try an op: `sys_try` takes the `Sys` capability, which the handler must be given, and `Reactor` is not one

//~ ERROR R-Sys @9
effect Net3 {
    once op send(c: &Fd, b: &Slice u8) -> Result<usize, Int>;
}
handler H[rx: Reactor](s: Slots[Unit, once]) for Net3 shared strict cross {
    once send(c: &Fd, b: &Slice u8) cont k {
        match sys_try[rx](op_send(c, b, 9223372036854775807)) {
            Some(r) => resume k(r),
            None => { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_send(c, b, 9223372036854775807)) }
        }
    }
    finally { slot_drop(self.s) }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    with ex = H[rx](slots[al]()) {
        ()
    };
    1
}
