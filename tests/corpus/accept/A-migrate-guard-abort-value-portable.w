// corpus.md §5.O.8 A-migrate-guard-abort-value-portable ✅ As R-migrate-guard-abort-value with an `Int` for the abort's value

// The abort carries `7`, plain data, across the guard's migration (value 7 on every path).
//~ OUTCOME value 7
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
handler F for Fl { fallible fail() { abort(7) } }
fn main[al: Alloc, th: Threads]() -> Int {
    let out = atomic<Int>(0);
    with ex = Mig[th](slots[al]()) {
        let m = with e = F { e.fail() on_abort { ex.wait() }; 0 };
        atomic_store(&out, m, SeqCst)
    };
    atomic_load(&out, SeqCst)
}
