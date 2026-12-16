// Systems.md §27.6 on real threads (`park_timeout_real_backends`). `main` first naps once through
// `Solo` on its own thread, whose device worker that attaches and keeps, so that it waits in its
// executor loops napping, counted a sleeper. Each of `rounds()` rounds then runs a fresh two-worker
// executor whose branch 0 (the main thread) first sleeps 1 ms, so branch 1 takes task A. A
// time-parks a key of its own for 3 ms, then spawns B, which is handed to branch 0, asleep by
// then, and time-parks key `w` for `deadline()` ns on branch 1's worker. B time-parks its own key
// for a random 0 to 4.2 ms (milliseconds, since epoll's timers fire on its `epoll_wait`'s
// millisecond bounds), then wakes `w` from branch 0's worker: every wake crosses workers, through
// the owner's cancel queue (`park_wake`), racing the park's timer and its owner's apply of the
// timer's completion. Each round's code is the park's answer (1 `true`, 2 `false`) plus the
// wake's (10 `true`, 20 `false`); R-Device clause 6 allows 11 (woken in flight), 21 (woken before
// its submit) and 22 (the timer first), never a wake answered `true` beside a park answering
// `false`, and each park and wake completes exactly once, so a lost or a doubled completion shows
// as a code outside those three. With a `deadline()` far past the test's limit only a wake
// completes the park, so a woken park whose timer was left armed hangs the run. `main` answers
// the bad rounds, then each code's count: bad * 10^12 + c11 * 10^8 + c21 * 10^4 + c22.
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    tail op wake(w: Waker) -> Bool;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
effect Warm {
    once op nap(d: Int) -> Unit;
}
handler Solo[rx: Reactor](s: Slots[Unit, once]) for Warm shared strict cross {
    once nap(d: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_timeout(d));
        ()
    }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[rx](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    tail wake(w: Waker) { slot_wake(self.s, w) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sys_run[sy](op_timeout(1000000));
                ()
            } else {
                ()
            };
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
fn rounds() -> Int { 500 }
fn deadline() -> Int { 2000000 }
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc, p: Panic]() -> Int {
    let r: Array[8] u8 = array_repeat(0u8, 8);
    let n = 0;
    let bad = 0;
    let c11 = 0;
    let c21 = 0;
    let c22 = 0;
    with wm = Solo[rx](slots[al]()) {
        wm.nap(1000)
    };
    loop {
        if n == rounds() { break } else { () };
        sys_run[sy](op_getrandom(array_view_mut(&mut r)));
        let wait = bit_and(wrap<u64, Int>(load_le<u64>[p](array_view(&r), 0usize)), 4194303);
        let got = atomic(0);
        with ex = Pool[rx, sy, th](slots[al]()) {
            let w = ex.waker();
            ex.spawn(|| -> Unit {
                let nap = ex.park(ex.waker(), 3000000);
                ex.spawn(|| -> Unit {
                    let slept = ex.park(ex.waker(), wait);
                    let b = ex.wake(w);
                    let o = fetch_add(&got, if b { 10 } else { 20 }, SeqCst);
                    ()
                });
                let q = ex.park(w, deadline());
                let o = fetch_add(&got, if q { 1 } else { 2 }, SeqCst);
                ()
            });
            ()
        };
        let g = atomic_load(&got, SeqCst);
        if g == 11 {
            c11 = c11 +% 1
        } else if g == 21 {
            c21 = c21 +% 1
        } else if g == 22 {
            c22 = c22 +% 1
        } else {
            bad = bad +% 1
        };
        n = n +% 1
    };
    bad *% 1000000000000 +% c11 *% 100000000 +% c21 *% 10000 +% c22
}
