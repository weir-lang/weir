// corpus.md §5.K.17 R-bound-clause-holds-a-value-over-a-task-that-is-let-go ❌ R-Bound: a clause with a guard for its value resumes a task, whose executor may end it past the guard (decision 16992)
//~ ERROR R-Bound @30
//~ UNCHECKED violation migration
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) } tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { loop { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { break } } };
        slot_drop(self.s)
    }
}
effect Act {
    once op op() -> Unit;
}
handler H[al: Alloc, fr: Free] for Act shared {
    once op() cont k {
        let r = rc[al](1);
        { resume k(()) } on_abort { destroy r };
        destroy r;
        event("after")
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Unit { with t = Exec[th](slots[al]()) {
    t.spawn(|| -> Unit { with c = H[al, fr] {
        c.op();
        t.yield_now()
    }
    });
    ()
}
}
