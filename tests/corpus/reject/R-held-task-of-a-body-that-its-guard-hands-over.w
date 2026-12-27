// corpus.md §5.S.2 R-held-task-of-a-body-that-its-guard-hands-over ❌ R-Escape: an `on_abort` guard hands an executor outside the aborted `with` a task that borrows a local of the `with`'s body, which the same abort ends
//~ ERROR R-Escape @31
//~ UNCHECKED violation cont-capture
// The local is no copy and nothing names it after, so the task alone shows that the borrow outlives it.
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) } once park(w: Waker) cont k { slot_park(self.s, w, k) } tail wake(w: Waker) { () } once readable(src: Int) cont k {
        let w = slot_new(self.s);
        slot_park(self.s, w, k)
    }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) } finally {
        par[th] i in 0..2 { if slot_next(self.s) {
            let k = slot_take(self.s);
            resume k(());
            slot_done(self.s)
        } else { () } };
        slot_drop(self.s)
    }
}
struct B: forget { v: Int, }
handler Catch for Throw {
    raise throw(m: Str) { 0 }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with ex = Pool[th](slots[al]()) { let n = with c = Catch { let z = B { v: 1 }; c.throw("stop") on_abort { ex.spawn(|| -> Unit { let r = &z; event("ran") }); }; 1 }; () };
    0
}
