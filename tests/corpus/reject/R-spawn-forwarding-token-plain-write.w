// corpus.md §5.K.18 R-spawn-forwarding-token-plain-write ❌ R-Spawn

// As A-bound-portable-forwarding-token with `Fwd` writing `self.k` plainly and a plain-writing `H`: `Fwd`'s token is non-portable by itself (`Fixed`), so R-Spawn stays in `f`, at each of its two tasks, and `e` is not narrowed: the plain-writing `H` is accepted for it (no R-Bound at `f[h]`). Data-race monitor. (executor mutation pass; kills `CapInfo::cause`'s `w.writes` guard → `false`, `sig_why`'s `==` → `!=`)
//~ ERROR R-Spawn @37
//~ ERROR R-Spawn @38
//~ UNCHECKED violation data-race
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
// --- case ---
effect E { tail op ping() -> Unit; }
handler H(mut n: Int) for E shared { tail ping() { self.n = self.n +% 1 } }
handler Fwd[e: E](mut k: Int) for E shared { tail ping() { self.k = self.k +% 1; e.ping() } }
fn f[e: E, th: Threads, al: Alloc]() -> Unit {
    with w = Fwd[e](0) {
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { w.ping() });
            x.spawn(|| -> Unit { w.ping() })
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with h = H(0) { f[h, th, al]() }; 0 }
