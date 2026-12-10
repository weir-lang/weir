// corpus.md §5.K.203 A-slots-store-take-before-new ✅ R-FrameAlloc clause 1, §4 sleep sets: the `slot_take` that frees a completed op's slot and another thread's `slot_new` on a table over a user backing do not commute, as the order decides whether the backing's `alloc` runs: both orders are explored under sleep sets as without them
// (kills `src/interp/slots.rs:175:9: replace M<'a, 'p, 't>::store_touch with ()`; decision 6252) The slot array's first chunk is full (eight slots, the eighth the reaped `op_timeout(0)`'s). Branch 0 takes the completed continuation, which frees its slot; branch 1 makes a slot, reusing that one when it runs after (two `alloc`s on `Log`: the state and the first chunk) and growing the array when it runs before (three). Nothing else either transition touches orders them, so without the table's storage resource the sleep sets prune the path that grows and lose `value 3`; the corpus harness compares both reductions.
//~ OUTCOME value 2
//~ OUTCOMES value 2 | value 3
effect Net {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler T[rx: Reactor, th: Threads](s: Slots[Unit, once], z: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally {
        let r = slot_reap[rx](self.s);
        par[th] b in 0..2 {
            if b == 0 {
                let o = fetch_add(self.z, 1, SeqCst);
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { () }
            } else {
                let w = slot_new(self.s);
                ()
            }
        };
        slot_drop(self.s)
    }
}
handler Log[up: Alloc](n: &Atomic[Int]) for Alloc shared region up {
    tail alloc(l: Layout) { let o = fetch_add(self.n, 1, SeqCst); up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let n = atomic(0);
    let z = atomic(0);
    with b = Log[al](&n) {
        with t = T[rx, th](slots[b](), &z) {
            let i = 0;
            loop { if i == 7 { break } else { let w = t.waker(); i = i +% 1 } };
            t.nap(t.waker(), 0)
        }
    };
    atomic_load(&n, SeqCst)
}
