// The turns of a loop that puts one more than a number in another, as often as a third counts: only
// the one that counts is stepped.
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler InTurn(s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
fn work[t: Tasks portable](p: Int, q: Int) -> Int {
    let a = 4;
    let i = 0;
    loop { if q == 3 { t.yield_now(); } else {}; i = i +% 1; if i < 2 {} else { break } };
    for k in 0usize..3usize {
        let n = 0;
        loop { a = p +% 1; n = n +% 1; if n < 3 {} else { break } };
    };
    a *% 1000 +% p
}
fn main[al: Alloc]() -> Int {
    let u = atomic(0);
    with t = InTurn(slots[al]()) { t.spawn(|| -> Unit { let q = fetch_add(&u, work[t](47, 1), SeqCst); }) };
    atomic_load(&u, SeqCst)
}
