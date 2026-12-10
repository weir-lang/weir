// corpus.md §5.R.8 R-fs-dir-escapes-task ❌ R-Escape: a function spawns a task that borrows the directory it then closes; the task may run after the close, so the directory capability would outlive its descriptor
// The tutorial's acceptor rule (lesson 20) for a directory: a `held` task may run until its executor's `finally` ends, past the `close` that ends `d` (R-Held clause 10). Unchecked, the task's `op_size` reads `d` after its scope ended (borrow-liveness).
//~ ERROR R-Escape @35
//~ UNCHECKED violation borrow-liveness
effect Dev {
    once op size(w: Waker, d: &Fd) -> Result<usize, Int>;
    tail op waker() -> Waker;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Files[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once size(w: Waker, d: &Fd) cont k { slot_submit[rx](self.s, w, k, op_size(d)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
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
            }
        };
        slot_drop(self.s)
    }
}
fn lend[ex: Dev](d: Fd) -> Unit {
    ex.spawn(|| -> Unit { let n = ex.size(ex.waker(), &d); () });
    ex.close(ex.waker(), d); ()
}
fn main[rx: Reactor, th: Threads, al: Alloc, sy: Sys]() -> Int {
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            with ex = Files[rx, th](slots[al]()) { lend[ex](d) };
            0
        },
        Err(e) => e
    }
}

//| // surface R-fs-dir-escapes-task
//| //~ ERROR R-Escape @44
//| // `lend` spawns a task that borrows the directory `d`, then closes `d`: the task may run after.
//| effect Dev {
//|     once fn size(w: Waker, d: &Fd) -> Result<usize, Int>;
//|     fn waker() -> Waker;
//|     linear fn close(w: Waker, fd: Fd);
//|     fn spawn(f: held fn());
//| }
//|
//| handler Files(s: Slots<Unit, once>): shared strict cross for Dev with Reactor, th: Threads {
//|     fn waker() {
//|         slot_new(self.s)
//|     }
//|     once fn size(w: Waker, d: &Fd) cont k {
//|         slot_submit(self.s, w, k, op_size(d))
//|     }
//|     linear fn close(w: Waker, fd: Fd) cont k {
//|         slot_submit(self.s, w, k, op_close(fd))
//|     }
//|     fn spawn(f: fn()) {
//|         slot_push_ready(self.s, task(f))
//|     }
//|     finally {
//|         par[th] i in 0..1 {
//|             loop {
//|                 if slot_next(self.s) {
//|                     let k = slot_take(self.s);
//|                     resume k(());
//|                     slot_done(self.s)
//|                 } else if slot_inflight(self.s) > 0 {
//|                     let n = slot_reap(self.s);
//|                     ()
//|                 } else {
//|                     break
//|                 }
//|             }
//|         };
//|         slot_drop(self.s)
//|     }
//| }
//|
//| fn lend(d: Fd) with ex: Dev {
//|     ex.spawn(|| { let n = ex.size(ex.waker(), &d); });
//|     ex.close(ex.waker(), d)
//| }
//|
//| fn main() -> Int with Reactor, Threads, Alloc, Sys {
//|     match sys_run(op_cwd()) {
//|         Ok(d) => {
//|             with ex = Files(slots()) { lend(d) };
//|             0
//|         },
//|         Err(e) => e,
//|     }
//| }
