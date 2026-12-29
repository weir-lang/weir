// corpus.md §5.K.208 R-migrate-rollback-of-what-the-abort-passes ❌ R-Migrate: the same where what suspends on the way is the rollback of a linear value
// Found by breaking the self-hosted check: without what `raised` (moves.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Migrate @21
//~ UNCHECKED outcome
effect Ex { linear op wait() -> Unit;}
handler Mig[th: Threads](s: Slots[Unit, linear]) for Ex shared strict cross {
    linear wait() cont k { slot_push_ready(self.s, k) }
    finally {
        par[th] i in 0..2 {};
        slot_drop(self.s)
    }
}
handler C for Throw<Option<Rc[heap] Int>> { raise throw(x: Option<Rc[heap] Int>) { x } }
fn go[t: Throw<Option<Rc[heap] Int>>, alloc: Alloc[heap]]() -> ! { t.throw(Some<Rc[heap] Int>(rc[alloc](7))) }
#[on_abort = rollback]
struct Tx: linear {}
fn rollback[ex: Ex](tx: Tx) -> Unit { ex.wait(); discard tx }
fn main[alloc: Alloc, th: Threads]() -> Int {
    let out = atomic<Int>(0);
    with ex = Mig[th](slots[alloc]()) { let res = {
        let r = with t = C { let tx = Tx {}; go[t, alloc]() on_abort tx;};
        match r { Some(x) => { let v = *x; destroy x; v }, None => 0 }
    };};
    atomic_load(&out, SeqCst)
}
