// corpus.md §5.O.8 A-migrate-guard-abort-value-unsuspended ✅ As R-migrate-guard-abort-value with a guard that does not suspend

// The guard only records an event, so the abort reaches `F`'s `with` on the thread that made its `Rc` (value 7, trace `guard`).
//~ OUTCOME value 7
//~ TRACE guard
effect Ex { linear op wait() -> Unit; }
handler Mig[th: Threads](s: Slots[Unit, linear]) for Ex shared strict cross {
    linear wait() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
effect Fl { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for Fl { fallible fail() { abort(rc[al](7)) } }
fn main[al: Alloc, fr: Free, th: Threads]() -> Int {
    let out = atomic<Int>(0);
    with ex = Mig[th](slots[al]()) {
        let r = with e = F[al] { e.fail() on_abort { event("guard") }; rc[al](0) };
        let m = *r;
        destroy[fr] r;
        atomic_store(&out, m, SeqCst)
    };
    atomic_load(&out, SeqCst)
}
