// corpus.md §5.R.6 A-io-loopback-until-order ✅ `slot_until_at[lb](self.s, i)` numbers the waits with a deadline in the order they were submitted, whatever order it is asked in, and anew once one of them ended, was completed or another was submitted (R-Device clause 11): five accepts until 10 to 50, the third ended, then the first, one until 60 submitted meanwhile
//~ OUTCOME value 0
//~ TRACE
effect Net {
    once op accept(l: &Fd, until: Int) -> Result<Fd, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler World[lb: Loopback](s: Slots[Unit, once]) for Net shared strict cross {
    once accept(l: &Fd, until: Int) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_accept(l, until)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        let ends = 0;
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let all = 0;
                for i in 0..slot_timed[lb](self.s) { all = all *% 100 +% slot_until_at[lb](self.s, i) };
                check(all, if ends == 0 { 1020304050 } else if ends == 1 { 1020405060 } else if ends == 2 { 20405060 } else if ends == 3 { 405060 } else if ends == 4 { 5060 } else { 60 }, "in order");
                if ends == 0 {
                    check(slot_until_at[lb](self.s, 3), 40, "the fourth");
                    check(slot_until_at[lb](self.s, 1), 20, "the second after it");
                    check(slot_until_at[lb](self.s, 1), 20, "the second again");
                    check(slot_until_at[lb](self.s, 0 -% 1), 9223372036854775807, "below the first");
                    check(slot_until_at[lb](self.s, 4), 50, "the fifth");
                    check(slot_end_at[lb](self.s, 2, 110), 1, "ended the third")
                } else if ends == 1 {
                    check(slot_until_at[lb](self.s, 1), 20, "the second");
                    check(slot_end_at[lb](self.s, 0, 110), 1, "ended the first")
                } else {
                    check(slot_end_at[lb](self.s, 0, 110), 1, "ended the next")
                };
                ends = ends +% 1
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn wait[n: Net, sy: Sys portable](l: &Fd, until: Int) -> Unit {
    match n.accept(l, until) { Ok(f) => { sys_run[sy](op_close(f)); event("accepted") }, Err(e) => check(e, 110, "another error") }
}
fn main[lb: Loopback, sy: Sys, al: Alloc]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            with n = World[lb](slots[al]()) {
                for i in 1..6 {
                    n.spawn(|| -> Unit {
                        wait[n, sy](&l, i *% 10);
                        if i == 3 { wait[n, sy](&l, 60) } else { () }
                    })
                }
            };
            sys_run[sy](op_close(l));
            0
        },
        Err(e) => e
    }
}
