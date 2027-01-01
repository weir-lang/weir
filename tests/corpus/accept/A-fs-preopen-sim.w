// corpus.md §5.R.8 A-fs-preopen-sim ✅ R-Path clause 3: `op_preopen(name)` opens a directory the root was handed by name; the simulated world is handed none, so every name answers `EACCES`, under `Sys` and under `Loopback`, and `op_cwd` stays the one directory there
// Under `weir run --dir <path>:data` the same program opens `data` (tests/cli.rs `preopened_directories`); here, in the simulated world, `data` is `EACCES` (13) whichever root device runs the op, and the working directory still opens.
//~ OUTCOME value 0
//~ TRACE sys: EACCES, loopback: EACCES, cwd
effect Pre {
    once op preopen(name: &Slice u8) -> Result<Fd, Int>;
}
handler Lb[lb: Loopback](s: Slots[Unit, once]) for Pre shared cross {
    once preopen(name: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_preopen(name)); () }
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
    let name: Array[4] u8 = array_repeat(0u8, 4);
    put_str[p](array_view_mut(&mut name), 0, "data");
    check(opened[sy](sys_run[sy](op_preopen(array_view(&name)))), 13, "sys: EACCES");
    with ex = Lb[lb](slots[al]()) { check(opened[sy](ex.preopen(array_view(&name))), 13, "loopback: EACCES") };
    check(opened[sy](sys_run[sy](op_cwd())), 0, "cwd");
    0
}
//| // surface A-fs-preopen-sim
//| // A directory handed by name opens with `op_preopen`; the simulated world is handed none, so `data` is `EACCES` (13) under `Sys` and under `Loopback`, and the working directory still opens.
//| effect Pre {
//|     once fn preopen(name: &[u8]) -> Result<Fd, Int>;
//| }
//|
//| handler Lb(s: Slots<Unit, once>): shared cross for Pre with Loopback {
//|     once fn preopen(name: &[u8]) cont k {
//|         let w = slot_new(self.s);
//|         slot_submit(self.s, w, k, op_preopen(name))
//|     }
//|     finally {
//|         loop {
//|             if slot_next(self.s) {
//|                 let k = slot_take(self.s);
//|                 resume k(());
//|                 slot_done(self.s)
//|             } else if slot_inflight(self.s) > 0 {
//|                 let n = slot_reap(self.s);
//|                 ()
//|             } else {
//|                 break
//|             }
//|         };
//|         slot_drop(self.s)
//|     }
//| }
//|
//| fn opened(r: Result<Fd, Int>) -> Int with Sys {
//|     match r {
//|         Ok(fd) => {
//|             sys_run(op_close(fd));
//|             0
//|         },
//|         Err(e) => e,
//|     }
//| }
//|
//| fn check(got: Int, want: Int, ok: Str) {
//|     if got == want { event(ok) } else { event("wrong") }
//| }
//|
//| fn main() -> Int with Sys, Loopback, Alloc, Panic {
//|     let name = [0u8; 4];
//|     name.put_str(0, "data");
//|     check(opened(sys_run(op_preopen(&name))), 13, "sys: EACCES");
//|     with ex = Lb(slots()) { check(opened(ex.preopen(&name)), 13, "loopback: EACCES") };
//|     check(opened(sys_run(op_cwd())), 0, "cwd");
//|     0
//| }
