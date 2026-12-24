// corpus.md §5.D.1 A-shield-around-resume-clause ✅ `shield` clause 3: a clause its handler's own shielded `resume` runs waits inside that `shield`, so cancelling what it waits on halts
// The first `b` waits on `x` outside any `shield`, and is resumed; the second's clause runs above the first's, inside `shield { resume k(()) }`, and `HA` cancels what it waits on.
//~ OUTCOME halt "cancel of a suspension inside `shield`"
//~ TRACE first
effect A { once op a() -> Unit; }
effect B { once op b() -> Unit; }
handler HA(n: Atomic[Int]) for A shared {
    once a() cont k { if fetch_add(&self.n, 1, SeqCst) == 1 { cancel k; 1 } else { resume k(()) } }
}
handler HB[c: A, al: Alloc] for B shared {
    once b() cont k {
        c.a() on_abort { event("cut"); cancel k };
        let r: Int = shield { resume k(()) };
        event("after");
        r +% 1
    }
}
fn main[al: Alloc]() -> Int {
    with x = HA(atomic(0)) { with y = HB[x, al] { y.b(); event("first"); y.b(); 5 } }
}
