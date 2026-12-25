// corpus.md §5.K.207 A-bound-finally-suspends-installer ✅ R-Bound: `Sc`'s `finally` pauses the task, and no op of `Sc` does: a `pub fn` may perform `fork` on it with no word of migration
// What a `finally` does is the installer's, at the `with`'s end. Value 3.
//~ OUTCOME value 3
effect Exec { once op pause() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler W[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    once pause() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }
        };
        slot_drop(self.s)
    }
}
effect Fork { tail op fork(k: Int) -> Unit; }
handler Sc[t: Exec portable migrates cross](n: &Atomic[Int]) for Fork shared cross {
    tail fork(k: Int) { let o = fetch_add(self.n, k, SeqCst); () }
    finally { t.pause() }
}
pub fn put[f: Fork](k: Int) -> Unit { f.fork(k) }
fn main[al: Alloc, th: Threads]() -> Int {
    let sum = atomic(1);
    with ex = W[th](slots[al]()) { with s = Sc[ex](&sum) { put[s](2) } };
    atomic_load(&sum, SeqCst)
}
