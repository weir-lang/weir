// corpus.md §5.K.208 R-migrate-finally-of-a-with-the-abort-passes ❌ R-Migrate: the throw carries a heap `Rc` out past `H`, whose `finally` suspends on an executor that may resume the task on another thread
// Found by breaking the self-hosted check: without what `leaves` (call.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Migrate @20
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
effect Hx { tail op nop() -> Unit;}
handler H[ex: Ex] for Hx { tail nop() {} finally { ex.wait() } }
fn main[alloc: Alloc, th: Threads]() -> Int {
    let out = atomic<Int>(0);
    with ex = Mig[th](slots[alloc]()) { let res = {
        let r = with t = C { with h = H[ex] { go[t, alloc]() } };
        match r { Some(x) => { let v = *x; destroy x; v }, None => 0 }
    };};
    atomic_load(&out, SeqCst)
}
