// corpus.md §5.K.17 A-clause-resumes-past-its-hop-and-its-finally ✅ a clause that goes on past its `resume`, and a `finally` that resumes what is queued and guards that by a `par`; found by the mutate fuzz (decision 16992)
//~ OUTCOME halt "`slot_take` with nothing taken"
effect E {
    once op wait() -> Unit;
    once op hop() -> Int;
}
handler H[th: Threads, al: Alloc](s: Slots[Unit, once]) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) } once hop() cont k {
        resume k(2);
        ()
    }
    finally {
        {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } on_abort { par[th] i in 0..2 { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { () } } };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc terminates]() -> Int {
    with e = H[th, al](slots[al]()) {
        let x = e.hop();
        ()
    };
    0
}
