// corpus.md §5.O.8 R-migrate-finally-abort-value ❌ R-Migrate

// Decision 12810 (stream GroupDraft's second route): as R-migrate-guard-abort-value with the suspension in the `finally` of `H`, a `with` the abort crosses, which performs `t.wait()` on `Mig`: the abort carries its `Rc` through that `finally` to the other worker (migration monitor).
//~ ERROR R-Migrate @31
//~ UNCHECKED violation migration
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
effect Fr { fallible op failr() -> Unit; }
handler FR[al: Alloc[heap]] for Fr { fallible failr() { abort(rc[al](7)) } }
effect E { tail op op() -> Unit; }
handler H[t: Ex] for E shared cross { tail op() { () } finally { t.wait() } }
fn main[al: Alloc, fr: Free, th: Threads]() -> Int {
    let out = atomic<Int>(0);
    with ex = Mig[th](slots[al]()) {
        let r = with e = FR[al] { with h = H[ex] { h.op(); e.failr() }; rc[al](0) };
        let m = *r;
        destroy[fr] r;
        atomic_store(&out, m, SeqCst)
    };
    atomic_load(&out, SeqCst)
}
//| let r = with FR { with H(atomic(0)) { op(); failr() }; rc(0) };
