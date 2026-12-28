// corpus.md §5.S.2 R-migrate-raised-value-across-a-suspending-finally ❌ R-Migrate: the `Rc` that the `throw` carries is held while the `finally` of `h` suspends under a migrating executor
//~ ERROR R-Migrate @27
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
handler C for Throw<Rc[heap] Int> { raise throw(x: Rc[heap] Int) { x } }
effect Hx { tail op nop() -> Unit; }
handler H[ex: Ex] for Hx { tail nop() { () } finally { ex.wait() } }
fn main[alloc: Alloc, f: Free, th: Threads]() -> Int {
    let out = atomic<Int>(0);
    with ex = Mig[th](slots[alloc]()) { let res = {
        let r = with t = C { with h = H[ex] { t.throw(rc[alloc](7)) } };
        let v = *r; destroy[f] r; v
    }; atomic_store(&out, res, SeqCst) };
    atomic_load(&out, SeqCst)
}
