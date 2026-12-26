// corpus.md §5.K.207 R-residual-task-of-a-limited-function ❌ R-Residual: a function `within` a limit installs an executor and hands it a task calling an extern, which the limit excludes
// Found beside R-residual-task-of-a-callee.
//~ ERROR R-Residual @43
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
effect Lg { tail op lg(n: Int) -> Unit; }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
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
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
limit pool = names any ground {heap, block, halt, thread, diverge};
fn g[th: Threads, al: Alloc]() -> Unit within pool { with ex = Pool[th](slots[al]()) { ex.spawn(|| -> Unit { poke(1); () }) } }
fn main[th: Threads, al: Alloc]() -> Int { g[th, al](); 1 }
