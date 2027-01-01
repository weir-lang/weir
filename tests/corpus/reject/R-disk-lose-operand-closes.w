// corpus.md §5.R.8 R-disk-lose-operand-closes ❌ R-Escape: `disk_lose`'s operands are checked as every built-in's (decision 3892's `check_operands`), so its `&Fd` is held while its `how` runs: a `how` that closes the descriptor leaves the first operand depending on a moved `Fd` (hole 4554, decision 4552)
// Accepted before, and the checked run read the closed descriptor (`violation[object-liveness]: a moved-out place is read`).
//~ UNCHECKED violation object-liveness
//~ ERROR R-Escape @44
// --- shared setup ---
effect Disk {
    tail op waker() -> Waker;
    once op cwd(w: Waker) -> Result<Fd, Int>;
    once op open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Tree[lb: Loopback](s: Slots[Unit, once]) for Disk shared strict cross {
    tail waker() { slot_new(self.s) }
    once cwd(w: Waker) cont k { slot_submit[lb](self.s, w, k, op_cwd()) }
    once open(w: Waker, dir: &Fd, path: &Slice u8, flags: Int) cont k { slot_submit[lb](self.s, w, k, op_openat(dir, path, flags, 0o644)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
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
// --- case ---
fn main[lb: Loopback, al: Alloc, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    put_str[p](array_view_mut(&mut name), 0, "f");
    let out = atomic(0);
    with t = Tree[lb](slots[al]()) {
        match t.cwd(t.waker()) {
            Ok(d) => {
                let opened = t.open(t.waker(), &d, array_view(&name), 7) on_abort { t.close(t.waker(), d); () };
                match opened {
                    Ok(f) => {
                        let n = disk_lose[lb](&f, { t.close(t.waker(), f); 0 });
                        atomic_store(&out, n, SeqCst)
                    },
                    Err(e) => ()
                };
                t.close(t.waker(), d);
                ()
            },
            Err(e) => ()
        }
    };
    atomic_load(&out, SeqCst)
}
