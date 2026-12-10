// corpus.md §5.O.8 R-migrate-guard-abort-value ❌ R-Migrate

// Decision 12810 (round r12676's review hole): `F`'s `fallible` clause aborts with `rc[al](7)`, and the guard on the abort's path performs `ex.wait()`, a `linear` op of the `strict cross` two-worker `Mig`, so the path resumes on either worker and the `with` takes an `Rc` made on the other (migration monitor). What an abort carries to its target is held while the code on its path runs (R-Edge clause 2).
//~ ERROR R-Migrate @29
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
effect Fl { fallible op fail() -> Unit; }
handler F[al: Alloc[heap]] for Fl { fallible fail() { abort(rc[al](7)) } }
fn main[al: Alloc, fr: Free, th: Threads]() -> Int {
    let out = atomic<Int>(0);
    with ex = Mig[th](slots[al]()) {
        let r = with e = F[al] { e.fail() on_abort { ex.wait() }; rc[al](0) };
        let m = *r;
        destroy[fr] r;
        atomic_store(&out, m, SeqCst)
    };
    atomic_load(&out, SeqCst)
}
//| let r = with F { fail() on_abort { wait() }; rc(0) };
