// The width of a `par` in a type narrower than the runtime's count, and none for a negative one.
effect Nop { tail op nop() -> Unit; }
handler Fan[th: Threads](n: u8, m: i16, got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..self.n { let o = fetch_add(self.got, from<u8, Int>(i) +% 1, SeqCst); () };
        par[th] i in 0..self.m { let o = fetch_add(self.got, 1000, SeqCst); () }
    }
}
fn main[th: Threads]() -> Int {
    let got = atomic(0);
    with t = Fan[th](5u8, 0i16 -% 3i16, &got) { t.nop() };
    atomic_load(&got, SeqCst)
}
