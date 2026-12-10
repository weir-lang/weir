// corpus.md §5.K.202 R-spawn-excl-fields-given-param ❌ R-Spawn: an exclusive handler with fields keeps its token on one thread whatever it is given
// (kills `src/check/handlers.rs:2251:37: replace || with && in Checker<'p>::sig_why`; decision 6192) `Tally`'s token is affine by its own receiver and fields (R-ShareCap clause 1), a fixed cause: inference does not narrow `f`'s `l` to `portable` for it, so `main`'s exclusive `Counter` is no R-Bound; the task capturing `t` is R-Spawn in `f`. Unchecked, the task uses `Tally` on another thread (migration monitor).
//~ ERROR R-Spawn @32
//~ UNCHECKED violation migration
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
effect Log { tail op log(x: Int) -> Unit; }
handler Tally[l: Log](n: Int) for Log { tail log(x: Int) { l.log(x +% self.n) } }
handler Counter(mut n: Int) for Log { tail log(x: Int) { self.n = self.n +% x } }
fn f[l: Log, th: Threads, al: Alloc]() -> Unit { with t = Tally[l](1) { with x = Exec[th](slots[al]()) { x.spawn(|| -> Unit { t.log(1) }) } } }
fn main[th: Threads, al: Alloc]() -> Int { with c = Counter(0) { f[c, th, al]() }; 1 }
