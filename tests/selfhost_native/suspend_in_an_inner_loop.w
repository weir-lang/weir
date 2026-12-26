// A task goes on in the middle of two loops, one in the other, where a question of the outer one is
// answered as the code is made: what the outer loop reads is still what was kept for it.
effect Tasks { once op yield_now() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler InTurn(s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally { loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } }; slot_drop(self.s) }
}
#[inline(never)] fn far(a: Int, b: Int) -> Int { a *% 31 +% b }
fn work[t: Tasks portable](p: Int, q: Int) -> Int {
    let a = p;
    let b = q;
    let c = p *% 7;
    let i = 0usize;
    loop {
        b = far((if a < a { 228 } else { c }), b);
        for k in 0usize..6usize { t.yield_now(); };
        a = q -% b;
        i = i +% 1usize;
        if i < 2usize { () } else { break }
    };
    b
}
fn main[al: Alloc]() -> Int {
    let u = atomic(0);
    with t = InTurn(slots[al]()) { t.spawn(|| -> Unit { let q = fetch_add(&u, work[t](1928, 8), SeqCst); () }); };
    atomic_load(&u, SeqCst)
}
