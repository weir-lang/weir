// Decision 6760: two tasks each open the working directory and close it, under an executor that
// does not resume a completed op's continuation at once. By `mode()` (the test replaces it): 0,
// two threads, each parking every other continuation it takes again (woken at once, so either
// thread may take it next); 1, one thread, holding every other continuation it takes in a
// `Queue` across the next take. `main` answers how many closes succeeded: 2, each task closing
// the descriptor its own `cwd` made. Natively both read another op's completion or none, and a
// close halted `a device op names no open descriptor`.
effect Dev {
    once op cwd() -> Result<Fd, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Open[rx: Reactor, th: Threads](s: Slots[Unit, once], mode: Int) for Dev shared strict cross {
    once cwd() cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_cwd()); () }
    linear close(fd: Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_close(fd)); () }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        if self.mode == 0 {
            par[th] i in 0..2 {
                let again = true;
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        if again {
                            let w = slot_new(self.s);
                            slot_park(self.s, w, k);
                            let b = slot_wake(self.s, w);
                            ()
                        } else {
                            resume k(())
                        };
                        again = if again { false } else { true };
                        slot_done(self.s)
                    } else if slot_inflight(self.s) > 0 {
                        let n = slot_reap[rx](self.s);
                        ()
                    } else {
                        break
                    }
                }
            }
        } else {
            let q: Queue[Unit, once] = queue();
            let queued = false;
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    if queued {
                        resume k(());
                        let j = pop(q);
                        queued = false;
                        resume j(())
                    } else {
                        push(q, k);
                        queued = true
                    };
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else if queued {
                    let j = pop(q);
                    queued = false;
                    resume j(())
                } else {
                    break
                }
            };
            drop_empty(q)
        };
        slot_drop(self.s)
    }
}
fn mode() -> Int { 0 }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let shut = atomic(0);
    with ex = Open[rx, th](slots[al](), mode()) {
        ex.spawn(|| -> Unit {
            match ex.cwd() {
                Ok(d) => match ex.close(d) { Ok(u) => { let o = fetch_add(&shut, 1, SeqCst); () }, Err(e) => () },
                Err(e) => ()
            }
        });
        ex.spawn(|| -> Unit {
            match ex.cwd() {
                Ok(d) => match ex.close(d) { Ok(u) => { let o = fetch_add(&shut, 1, SeqCst); () }, Err(e) => () },
                Err(e) => ()
            }
        });
        ()
    };
    atomic_load(&shut, SeqCst)
}
