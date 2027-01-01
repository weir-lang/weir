// Decisions 4137, 4155: `op_close` answers the error a file's data met on its way to the device. The
// test runs the binary with `/dev` as its working directory: a write to `full` fails `ENOSPC`
// (28), and its close is `Ok`, though `fdatasync` of a character device says `EINVAL` (decision 17421), first
// as blocking calls (`sys_run`, no worker), then through a completion executor (the file pool). The
// failed write leaves nothing to sync, so `full` is opened `WRITE | TRUNC` (10), which a close
// owes a sync for (decision 4508).
// `main` returns 28002800.
effect Fs {
    once op cwd() -> Result<Fd, Int>;
    once op open(d: &Fd, path: &Slice u8, flags: Int) -> Result<Fd, Int>;
    once op write_at(f: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    linear op close(f: Fd) -> Result<Unit, Int>;
}
handler Files[rx: Reactor](s: Slots[Unit, once]) for Fs shared cross {
    once cwd() cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_cwd()); () }
    once open(d: &Fd, path: &Slice u8, flags: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_openat(d, path, flags, 0o644)); () }
    once write_at(f: &Fd, b: &Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_write_at(f, b, off)); () }
    linear close(f: Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_close(f)); () }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[rx](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn count_code(r: Result<usize, Int>) -> Int { match r { Ok(n) => 0, Err(e) => e } }
fn unit_code(r: Result<Unit, Int>) -> Int { match r { Ok(u) => 0, Err(e) => e } }
// Blocking calls: the write's errno times 100 plus the close's.
fn blocking[sy: Sys](name: &Slice u8, data: &Slice u8) -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            // WRITE
            let r = match sys_run[sy](op_openat(&d, name, 10, 0o644)) {
                Ok(f) => {
                    let w = count_code(sys_run[sy](op_write_at(&f, data, 0usize)));
                    w *% 100 +% unit_code(sys_run[sy](op_close(f)))
                },
                Err(e) => 0 -% e
            };
            sys_run[sy](op_close(d));
            r
        },
        Err(e) => 0 -% e
    }
}
fn main[rx: Reactor, sy: Sys, al: Alloc, p: Panic]() -> Int {
    let name: Array[4] u8 = array_repeat(0u8, 4);
    let n = put_str[p](array_view_mut(&mut name), 0usize, "full");
    let data: Array[1] u8 = array_repeat(0u8, 1);
    let first = blocking[sy](array_view(&name), array_view(&data));
    let second = 0;
    with fs = Files[rx](slots[al]()) {
        match fs.cwd() {
            Ok(d) => {
                let o = fs.open(&d, array_view(&name), 10) on_abort { fs.close(d); () };
                second = match o {
                    Ok(f) => {
                        let w = count_code(fs.write_at(&f, array_view(&data), 0usize) on_abort { fs.close(f); fs.close(d); () });
                        w *% 100 +% unit_code(fs.close(f) on_abort { fs.close(d); () })
                    },
                    Err(e) => 0 -% e
                };
                fs.close(d); ()
            },
            Err(e) => { second = 0 -% e }
        }
    };
    first *% 10000 +% second
}
